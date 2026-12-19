-- Prove2me | Theorems.hex_9a.hex_73.Thm_TestableSanitization_Robust_torus_ratio_programs
-- name    : TestableSanitization.Robust.torus_ratio_programs
-- status  : Open
-- author  : @Brian Carpenter
-- created : 2026-12-19T08:23:53.079252+00:00
-- url     : https://prove2.me/theorems/9a735d9d-b7ca-53a7-8b99-476993b2d264
-- title:
--   Isolation and deterministic evaluation using two stored torus vectors and a ratio of averages
-- statement:
--   Implement the isolation test and a deterministic evaluator driven by two uniform vectors. This is an original sufficient condition for the finite-grid score problem of Theorem 1. It replaces a stochastic accuracy requirement by a specific evaluation rule and single-point integral identities.
--
--   For each $d\ge1$, $\alpha>1$, $\eta,\zeta\in(0,1/2)$ and $\mu>0$, find admissible programs $P,E$, with $E$ deterministic, working at every input $r>0$. For every measurable binary classifier $f$ and law $D$ of first norm moment at most $\mu$, put $L=\alpha r$ and use the mission parameters $s,b$ from Eq. (1) and $m,K$ from Eq. (4) with $a=\eta/3$.
--
--   1. On every stream accept exactly when the isolation statistic on samples $i$ and ball draws $iK+j$ is at most $a$, using zero-based indexing.
--   2. Use sites $q_i$ for $0\le i<n$, with $n>0$, and an index function $I$ satisfying $\|y-q_{I(y)}\|\le s/(16\sqrt d)$ on the cube $|y_j|\le r+2\mu/\eta$.
--   3. For Haar probability $\nu$ on the unit $d$-torus, give measurable functions $g_i$ with $|g_i|\le1$, $\int |g_i|\,d\nu=p>0$ and $\int g_i\,d\nu=p\mathbb E_{Z\sim U}f(q_i+sZ)$. Choose $N>0$ with $\zeta Np^2\ge512n$.
--   4. Let $A,B$ be the first and second blocks of $d$ uniform stream entries reduced modulo one. At site $i$ use the ratio $G_i$ of the average of $g_i(jA+B)$ to the average of $|g_i(jA+B)|$ over $0\le j<N$, with zero denominator giving zero. On every accepting memory, evaluation must be total and flip $f(y)$ exactly when $(1-f(y)G_{I(y)})/2>3/5$.
--
--   For universal $C>0$ and natural $k$, let $M=\log(1/\zeta)/\eta$, $Q=M\log(M/\zeta)(L/s)^d$. At every step and on every stream require construction costs at most $CM+C$ samples, $CQ+C$ queries and $C(dQ+d^2\log(1+\mu/r))\log^k(2+d+1/\eta+1/\zeta)+C$ work. Only construction is charged.
--
--   A candidate for $g_i$ maps a torus representative to the centered cube $[-1,1)^d$, returns zero outside the unit ball and returns the queried label at the scaled and translated point inside it. The ratio cancels the volume normalization. The program implementation and cost bounds are part of the problem.
-- source:
--   Original construction subgoal for TestableSanitization.Robust.grid_score_programs. The isolation parameters and costs refer to Cai et al., Testable Sanitization via Boundary Geometry, Theorem 1 p. 9, Eqs. (1), (4) and Algorithm 3 pp. 22–24. The two-vector ratio method is proposed here.

import Mathlib
import Definitions.hex_80.hex_03.Def_TestableSanitization_Robust_Sanitizer
import Definitions.hex_79.hex_33.Def_TestableSanitization_Robust_Params

open MeasureTheory

namespace TestableSanitization.Robust

theorem torus_ratio_programs :
    ∃ (C : ℝ) (k : ℕ), 0 < C ∧
      ∀ (d : ℕ) (α η ζ μ : ℝ), 1 ≤ d → 1 < α → 0 < η → η < 1 / 2 → 0 < ζ → ζ < 1 / 2 → 0 < μ →
        ∃ P E : Program, Admissible P ∧ Admissible E ∧ Deterministic E ∧
          (∀ r : ℝ, 0 < r → ∀ f : Pt d → ℝ, IsClassifier f →
            ∀ (D : Measure (Pt d)) [IsProbabilityMeasure D],
            (∫⁻ x, ENNReal.ofReal ‖x‖ ∂D) ≤ ENNReal.ofReal μ →
            let L := α * r
            let b := bParam d L r
            let m := mParam (η / 3) ζ
            let K := KParam b m ζ
            let s := sParam d L r
            ∃ (n : ℕ) (q : Fin n → Pt d) (idx : Pt d → Fin n)
              (g : Fin n → (Fin d → UnitAddCircle) → ℝ) (p : ℝ) (N : ℕ),
              0 < n ∧ 0 < p ∧ 0 < N ∧ 512 * (n : ℝ) ≤ ζ * N * p^2 ∧
              (∀ y : Pt d, (∀ i, |y i| ≤ r + μ / (η / 2)) →
                ‖y - q (idx y)‖ ≤ s / (16 * Real.sqrt d)) ∧
              let ν := Measure.pi fun _ : Fin d => AddCircle.haarAddCircle (T := 1)
              let S := fun ω : Streams d =>
                ((fun i : Fin d => ((ω.2.1 i.val : ℝ) : UnitAddCircle)),
                 (fun i : Fin d => ((ω.2.1 (d+i.val) : ℝ) : UnitAddCircle)))
              (∀ i, Measurable (g i) ∧ (∀ x, |g i x| ≤ 1) ∧
                (∫ x, |g i x| ∂ν) = p ∧
                (∫ x, g i x ∂ν) = p * ∫ z, f (q i + s • z) ∂U d) ∧
              let avg := fun (h : (Fin d → UnitAddCircle) → ℝ) (ω : Streams d) =>
                (∑ j : Fin N, h (j.val • (S ω).1 + (S ω).2)) / N
              let G := fun i ω => avg (g i) ω / avg (fun x => |g i x|) ω
              ∀ ω : Streams d,
                (Accepts P d f (inputs d α η ζ μ r) ω ↔
                  isoStat f L b m K (fun i => ω.1 i.val,
                    fun i j => ω.2.2 (i.val * K + j.val)) ≤ η / 3) ∧
                ∀ M, AcceptsWith P d f (inputs d α η ζ μ r) ω M →
                  EvalTotal E d f M ∧
                  outputFn E d f M = fun y =>
                    if 3 / 5 < (1 - f y * G (idx y) ω) / 2 then -f y else f y) ∧
          CostBounded d α η ζ μ
            (fun _ => C * (Real.log (1 / ζ) / η) + C)
            (fun r => C * ((Real.log (1 / ζ) / η) * Real.log ((Real.log (1 / ζ) / η) / ζ) *
                (α * r / sParam d (α * r) r) ^ d) + C)
            (fun r => C * ((d : ℝ) * ((Real.log (1 / ζ) / η) *
                Real.log ((Real.log (1 / ζ) / η) / ζ) * (α * r / sParam d (α * r) r) ^ d) +
                (d : ℝ) ^ 2 * Real.log (1 + μ / r)) *
                Real.log (2 + d + 1 / η + 1 / ζ) ^ k + C)
            P := by sorry

end TestableSanitization.Robust

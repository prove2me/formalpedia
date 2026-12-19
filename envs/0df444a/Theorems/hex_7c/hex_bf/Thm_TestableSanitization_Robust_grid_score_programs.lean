-- Prove2me | Theorems.hex_7c.hex_bf.Thm_TestableSanitization_Robust_grid_score_programs
-- name    : TestableSanitization.Robust.grid_score_programs
-- status  : Open
-- author  : @Brian Carpenter
-- created : 2026-12-19T08:00:22.635692+00:00
-- url     : https://prove2.me/theorems/7cbfcd43-22ae-59af-9654-46a7b4bdd409
-- title:
--   Real-RAM isolation test and finite-grid evaluation with pointwise mean-square guarantees
-- statement:
--   Construct admissible real-RAM programs $P,E$, with $E$ deterministic, for the following finite-grid version of isolation and correction. This is a proposed sufficient condition for the implementation subgoal of Theorem 1. The grid and mean-square requirement are specific to this reduction.
--
--   For every $d\ge1$, $\alpha>1$, $0<\eta,\zeta<1/2$ and $\mu>0$, the same pair must work at every input radius $r>0$. Fix a measurable binary classifier $f$ and a law $D$ of first norm moment at most $\mu$. Set $L=\alpha r$, let $s,b$ be the correction radius and threshold of Eq. (1), and take $m,K$ from Eq. (4) with $a=\eta/3$.
--
--   * On every stream, accept exactly when the isolation statistic is at most $a$, using sample $i$ and ball draws $iK+j$ for $0\le i<m$, $0\le j<K$.
--   * Choose a finite grid of $n>0$ sites $q_i$ and an index function $I$ such that $\|y-q_{I(y)}\|\le s/(16\sqrt d)$ whenever all coordinates of $y$ have magnitude at most $r+2\mu/\eta$.
--   * For each site give a measurable real score $G_i$ on the streams. Its mean squared error about $\mathbb E_{Z\sim U}f(q_i+sZ)$ must be at most $\zeta/(128n)$. The scores may share randomness.
--   * For every accepting memory, evaluation must be total and must flip $f(y)$ exactly when $(1-f(y)G_{I(y)})/2>3/5$. This condition applies at every input, including outside the cube.
--
--   For universal $C>0$ and natural $k$, put $M=\log(1/\zeta)/\eta$ and $Q=M\log(M/\zeta)(L/s)^d$. On all streams and at every step, construction may use at most $CM+C$ samples, $CQ+C$ queries and
--   $$C(dQ+d^2\log(1+\mu/r))\log^k(2+d+1/\eta+1/\zeta)+C$$
--   work. Only construction is charged. Evaluation may compute scores on demand from stored randomness. In particular, producing and storing a separate estimate per grid site during construction is unnecessary.
-- source:
--   Original sufficient condition for TestableSanitization.Robust.isolation_correction_programs, based on Cai et al., Testable Sanitization via Boundary Geometry, Theorem 1 p. 9, Algorithm 3 p. 23, Eqs. (1), (4) and (5), pp. 22–25. The per-site mean-square condition is introduced for this reduction.

import Mathlib
import Definitions.hex_80.hex_03.Def_TestableSanitization_Robust_Sanitizer
import Definitions.hex_79.hex_33.Def_TestableSanitization_Robust_Params

open MeasureTheory

namespace TestableSanitization.Robust

theorem grid_score_programs :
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
              (G : Fin n → Streams d → ℝ),
              0 < n ∧
              (∀ y : Pt d, (∀ i, |y i| ≤ r + μ / (η / 2)) →
                ‖y - q (idx y)‖ ≤ s / (16 * Real.sqrt d)) ∧
              (∀ i, Measurable (G i) ∧
                (∫⁻ ω, ENNReal.ofReal ((G i ω - ∫ z, f (q i + s • z) ∂U d)^2) ∂streamLaw D)
                  ≤ ENNReal.ofReal (ζ / (128 * n))) ∧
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

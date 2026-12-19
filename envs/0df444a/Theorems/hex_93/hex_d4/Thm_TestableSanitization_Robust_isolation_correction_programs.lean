-- Prove2me | Theorems.hex_93.hex_d4.Thm_TestableSanitization_Robust_isolation_correction_programs
-- name    : TestableSanitization.Robust.isolation_correction_programs
-- status  : Open
-- author  : @Brian Carpenter
-- created : 2026-12-19T07:45:57.995484+00:00
-- url     : https://prove2.me/theorems/93d43d9d-8475-5ad5-a374-b3afa8adb5e0
-- title:
--   Isolation and correction programs with a uniform local estimator and radius-dependent work bound
-- statement:
--   Construct the two real-RAM programs for the isolation test and local correction in Theorem 1. This is an intermediate implementation problem derived from the mission statement. It asks for a coupling to the ideal experiment and an accurate evaluator, leaving the distributional guarantees to the proved milestones.
--
--   There must be universal $C>0$ and $k\in\mathbb N$. For every $d\ge1$, $\alpha>1$, $0<\eta,\zeta<1/2$ and $\mu>0$, construct admissible programs $P,E$ with $E$ deterministic. They must work for every input radius $r>0$. For every measurable binary classifier $f$ and probability law $D$ with first norm moment at most $\mu$, set $L=\alpha r$, $s=sParam(d,L,r)$, $b=bParam(d,L,r)$, $m=mParam(\eta/3,\zeta)$ and $K=KParam(b,m,\zeta)$.
--
--   Give a measure-preserving map from the input streams to the ideal isolation experiment of $m$ points with $K$ perturbations per point. Outside an exceptional set of stream probability at most $\zeta/2$, require both of the following.
--
--   * The program accepts exactly when the empirical isolation statistic of those draws is at most $\eta/3$.
--   * For every accepting final memory, the evaluator is total. There is a function $H$ approximating the local disagreement probability at scale $s$ to absolute error at most $1/8$ throughout the coordinate cube $|y_i|\le r+2\mu/\eta$. At every input $y$ the evaluator flips $f(y)$ exactly when $H(y)>3/5$.
--
--   Put $M=\log(1/\zeta)/\eta$ and $Q=M\log(M/\zeta)(L/s)^d$. Require worst-case construction costs at every time on all streams of at most $CM+C$ samples, $CQ+C$ queries and
--   $$C(dQ+d^2\log(1+\mu/r))\log^k(2+d+1/\eta+1/\zeta)+C$$
--   work. The radius dependence here is the printed Theorem 1 requirement. A bound with $\log(2+\mu/r)$ alone does not establish this for small $\mu/r$. The factor $(L/s)^d$ is kept explicit so that Equation (8) can be applied separately.
-- source:
--   Derived implementation subgoal for Cai, Mamali, Sotiraki, Yu and Zampetakis, Testable Sanitization via Boundary Geometry, Theorem 1 p. 9 and §4.1, Algorithm 3 p. 23, Eqs. (1), (4), (5), (8), pp. 22–27. The coupling and constants are specific to this reduction.

import Mathlib
import Definitions.hex_80.hex_03.Def_TestableSanitization_Robust_Sanitizer
import Definitions.hex_79.hex_33.Def_TestableSanitization_Robust_Params

open MeasureTheory

namespace TestableSanitization.Robust

theorem isolation_correction_programs :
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
            ∃ (F : Streams d → (Fin m → Pt d) × (Fin m → Fin K → Pt d)) (N : Set (Streams d)),
              MeasurePreserving F (streamLaw D) (isoLaw D m K) ∧
              streamLaw D N ≤ ENNReal.ofReal (ζ / 2) ∧
              ∀ ω, ω ∉ N →
                (Accepts P d f (inputs d α η ζ μ r) ω ↔ isoStat f L b m K (F ω) ≤ η / 3) ∧
                ∀ M, AcceptsWith P d f (inputs d α η ζ μ r) ω M →
                  EvalTotal E d f M ∧ ∃ H : Pt d → ℝ,
                    (∀ y : Pt d, (∀ i, |y i| ≤ r + μ / (η / 2)) →
                      |H y - lns f (sParam d L r) y| ≤ 1 / 8) ∧
                    outputFn E d f M = fun y => if 3 / 5 < H y then -f y else f y) ∧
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

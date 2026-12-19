-- Prove2me | Theorems.hex_92.hex_fc.Thm_Gaps246_smooth_witness_50
-- name    : Gaps246.smooth_witness_50
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T20:26:06.131168+00:00
-- url     : https://prove2.me/theorems/92fce157-e5d8-5e51-a65d-b443fede0ad1
-- title:
--   A smooth enlarged-simplex sieve witness in dimension 50 with positive slack
-- statement:
--   There exist $0\leq\varepsilon\leq1$, $0<\theta<1/2$, $0<\delta<\theta/2$ and a smooth real weight supported in the enlarged simplex in dimension 50 such that $(1+\varepsilon)\theta<1$ and the squared norm is strictly below $(\theta/2-\delta)$ times the sum of the marginal energies.
-- source:
--   Axiom Math, PrimeGapsLib (Apache 2.0), https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477/PrimeGapsTheory/Gap246/Endgame and PrimeGapsCert/Gap246/Witness.lean. Application of the smooth conversion to the explicit certificate.

import Definitions.hex_b6.hex_b1.Def_PG246_Simplex
open MeasureTheory Gaps246

theorem Gaps246.smooth_witness_50 :
    ∃ ε θ : ℝ, 0 ≤ ε ∧ ε ≤ 1 ∧ 0 < θ ∧ θ < 1 / 2 ∧ 1 + ε < 1 / θ ∧
    ∃ F : EuclideanSpace ℝ (Fin 50) → ℝ, ContDiff ℝ (⊤ : ℕ∞) F ∧
      Function.support F ⊆ enlargedSimplex 50 ε ∧
      ∃ δ : ℝ, δ ∈ Set.Ioo (0 : ℝ) (θ / 2) ∧ (1 + ε) * θ < 1 ∧
        (∫ x in enlargedSimplex 50 ε, (F x) ^ 2) <
          (θ / 2 - δ) * (∑ m, jEps 50 ε m F) := by sorry

-- Prove2me | Theorems.hex_4f.hex_9f.Thm_BilatMatch_finite_grid_optimizer
-- name    : BilatMatch.finite_grid_optimizer
-- status  : Open
-- author  : @plainreed
-- created : 2026-11-29T13:34:52.000681+00:00
-- url     : https://prove2.me/theorems/4f9fccb5-297d-5775-95af-43a434c7da08
-- title:
--   A normalized positive-surplus optimizer on finite report grids
-- statement:
--   For a finite valid matching market, suppose each prior is carried by its finite report grid in a common bounded interval and each grid contains the two endpoints. For every nonnegative multiplier there is an admissible mechanism whose fixed-multiplier objective is at least the whole-line optimum. Its interim trade probabilities have the incentive-compatible monotonicities on the grids, its transfers are the normalized own-report envelope payments there, and it trades only on strictly positive-surplus edges at every grid profile. The grids may include reports with zero prior mass.
-- source:
--   Supporting statement for Lemma B.6, Liu, Qin and Wang, held STOC submission 1538, p. 34. The paper invokes its Lemmas 2.1 and 3.6 for the finite normalized optimizer. https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1538.pdf

import Mathlib
import Definitions.hex_76.hex_10.Def_BilatMatch_rounding
import Definitions.hex_08.hex_d3.Def_BilatMatch_ValphaOn

open MeasureTheory

namespace BilatMatch

/-- Existence of the normalized positive-surplus optimizer used in the proof of
Lemma B.6 (Liu, Qin and Wang, p. 34; cf. Lemmas 2.1 and 3.6).
The finite report grids can contain zero-mass reports. The objective is
compared to the whole-line benchmark, while the optimizer's monotonicity,
envelope normalization, and strict-surplus guarantee hold on the grids. -/
theorem finite_grid_optimizer {B S : Type*} [Fintype B] [Fintype S]
    (J : Market B S) (hJ : J.IsValid) (α : ℝ) (hα : 0 ≤ α)
    (L U : ℝ) (hLU : L ≤ U) (D : B ⊕ S → Set ℝ)
    (hD : ∀ u, (D u).Finite ∧ L ∈ D u ∧ U ∈ D u ∧ D u ⊆ Set.Icc L U)
    (hJD : ∀ u, J.law u (D u)ᶜ = 0) :
    ∃ A : Mechanism J, A.Admissible ∧
      (∀ i, MonotoneOn (A.interimXB i) (D (Sum.inl i))) ∧
      (∀ j, AntitoneOn (A.interimXS j) (D (Sum.inr j))) ∧
      A.IsNormalizedEnvelope D ∧ A.PosSurplusOn (domainProfiles D) ∧
      Valpha J α ≤ ((A.GFT + α * A.Rev : ℝ) : EReal) := by sorry

end BilatMatch

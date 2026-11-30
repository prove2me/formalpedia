-- Prove2me | Theorems.hex_9d.hex_51.Thm_GlobalTheory_TorusFourier_exists_bound
-- name    : GlobalTheory.TorusFourier.exists_bound
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:14:27.825783+00:00
-- url     : https://prove2.me/theorems/9d510c00-c1e7-58f5-8723-26516b1134c9
-- title:
--   Torus Fourier: exists bound
-- statement:
--   The Torus Fourier construction uses the exists bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/CountableOfIsAddFundamentalDomain.lean#L206-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/CountableOfIsAddFundamentalDomain.lean#L206-L214

import Mathlib
import Definitions.hex_88.hex_be.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TofTorMkCIsQuotientMap
import Definitions.hex_8a.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CountableOfIsAddFundamentalDomain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open MeasureTheory Complex Module
open scoped Pointwise
noncomputable section
open GlobalTheory.TorusFourier
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W] {μ : Measure W} [μ.IsAddHaarMeasure]
omit [MeasurableSpace W] [BorelSpace W]

theorem GlobalTheory.TorusFourier.exists_bound (L : Submodule ℤ W) [DiscreteTopology L] [IsZLattice ℝ L] {f : W → ℂ}
    (hc : Continuous f) (hf : ∀ l ∈ L, ∀ x, f (x + l) = f x) : ∃ C, ∀ x, ‖f x‖ ≤ C := by sorry

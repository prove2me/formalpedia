-- Prove2me | Theorems.hex_72.hex_db.Thm_GlobalTheory_TorusFourier_setIntegral_add_right
-- name    : GlobalTheory.TorusFourier.setIntegral_add_right
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:04:05.176537+00:00
-- url     : https://prove2.me/theorems/72db103a-9e75-5d14-aed5-d4d84a4adcc1
-- title:
--   Torus Fourier: set Integral add right
-- statement:
--   The Torus Fourier construction uses the set Integral add right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/CountableOfIsAddFundamentalDomain.lean#L125-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/CountableOfIsAddFundamentalDomain.lean#L125-L136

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

theorem GlobalTheory.TorusFourier.setIntegral_add_right {Γ : AddSubgroup W} [Countable Γ] {D : Set W}
    (hD : IsAddFundamentalDomain Γ D μ) {g : W → ℂ} (hg : ∀ l ∈ Γ, ∀ x, g (x + l) = g x)
    (a : W) : ∫ x in D, g (x + a) ∂μ = ∫ x in D, g x ∂μ := by sorry

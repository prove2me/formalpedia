-- Prove2me | Theorems.hex_94.hex_fa.Thm_GlobalTheory_TorusFourier_periodic_span
-- name    : GlobalTheory.TorusFourier.periodic_span
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:03:53.005906+00:00
-- url     : https://prove2.me/theorems/94fac1aa-1069-57ed-8bf3-9a1e5e5f6223
-- title:
--   Torus Fourier: periodic span
-- statement:
--   The Torus Fourier construction uses the periodic span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/CountableOfIsAddFundamentalDomain.lean#L80-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/CountableOfIsAddFundamentalDomain.lean#L80-L87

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
variable {W W₁ : Type*} [AddCommGroup W] [Module ℝ W] [AddCommGroup W₁] [Module ℝ W₁]

theorem GlobalTheory.TorusFourier.periodic_span {ι : Type*} (ω : ι → W) {f : W → ℂ} (hf : ∀ i x, f (x + ω i) = f x) :
    ∀ l ∈ Submodule.span ℤ (Set.range ω), ∀ x, f (x + l) = f x := by sorry

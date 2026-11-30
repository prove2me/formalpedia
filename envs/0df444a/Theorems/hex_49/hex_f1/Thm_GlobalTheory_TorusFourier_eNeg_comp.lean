-- Prove2me | Theorems.hex_49.hex_f1.Thm_GlobalTheory_TorusFourier_eNeg_comp
-- name    : GlobalTheory.TorusFourier.eNeg_comp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:04:05.488955+00:00
-- url     : https://prove2.me/theorems/49f1083e-fba7-5282-b754-6f92e15e789e
-- title:
--   Torus Fourier: e Neg comp
-- statement:
--   The Torus Fourier construction uses the e Neg comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/CountableOfIsAddFundamentalDomain.lean#L38-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/CountableOfIsAddFundamentalDomain.lean#L38-L39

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

theorem GlobalTheory.TorusFourier.eNeg_comp (χ : W →ₗ[ℝ] ℝ) (j : W₁ →ₗ[ℝ] W) (s : W₁) :
    eNeg (χ ∘ₗ j) s = eNeg χ (j s) := by sorry

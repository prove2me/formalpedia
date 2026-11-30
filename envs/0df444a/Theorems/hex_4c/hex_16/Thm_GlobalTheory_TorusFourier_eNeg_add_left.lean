-- Prove2me | Theorems.hex_4c.hex_16.Thm_GlobalTheory_TorusFourier_eNeg_add_left
-- name    : GlobalTheory.TorusFourier.eNeg_add_left
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T14:34:18.897743+00:00
-- url     : https://prove2.me/theorems/4c1686b0-c66d-5b41-bf55-02ae78c70215
-- title:
--   Torus Fourier: e Neg add left
-- statement:
--   The Torus Fourier construction uses the e Neg add left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/CountableOfIsAddFundamentalDomain.lean#L33-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/CountableOfIsAddFundamentalDomain.lean#L33-L34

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

theorem GlobalTheory.TorusFourier.eNeg_add_left (χ ψ : W →ₗ[ℝ] ℝ) (a : W) : eNeg (χ + ψ) a = eNeg χ a * eNeg ψ a := by sorry

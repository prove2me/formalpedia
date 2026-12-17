-- Prove2me | Theorems.hex_8c.hex_33.Thm_GlobalTheory_T_admissible_form_eq_mul_point_class_value
-- name    : GlobalTheory.T.admissible_form_eq_mul_point_class_value
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T03:16:55.380474+00:00
-- url     : https://prove2.me/theorems/8c339fde-1ea8-53f2-8ede-5caead096be3
-- title:
--   T: admissible form eq mul point class value
-- statement:
--   The T construction uses the admissible form eq mul point class value property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AdmissibleFormEqMulPointClassValueStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AdmissibleFormEqMulPointClassValueStatement.lean#L8-L9

import Mathlib
import Definitions.hex_80.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdmissibleFormEqMulPointClassValue
import Definitions.hex_a2.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SchubGamApply
import Definitions.hex_d6.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdmissibleFormEqMulPointClassValueStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.admissible_form_eq_mul_point_class_value : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (P : MvPolynomial ((E →+* ℂ) × ℕ) ℝ), ∃ β : ℝ, ∀ Θ : MvPolynomial ((E →+* ℂ) × ℕ) ℝ →ₗ[ℝ] ℝ, GlobalTheory.Schubert.admitted H Dw Θ → Θ P = β * Θ (GlobalTheory.LieBase.pointPoly H Dw) := by sorry

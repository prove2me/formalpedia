-- Prove2me | Theorems.hex_5d.hex_71.Thm_GlobalTheory_T_integrableOn_im_rpow_mul_exp_unitStrip_one_le
-- name    : GlobalTheory.T.integrableOn_im_rpow_mul_exp_unitStrip_one_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T16:41:47.543226+00:00
-- url     : https://prove2.me/theorems/5d7136c9-59ff-5453-98e1-38bc8466eea9
-- title:
--   T: integrable On im rpow mul exp unit Strip one le
-- statement:
--   The T construction uses the integrable On im rpow mul exp unit Strip one le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IntegrableOnImRpowMulExpUnitStripOneLeStatement.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IntegrableOnImRpowMulExpUnitStripOneLeStatement.lean#L13-L14

import Mathlib
import Definitions.hex_d6.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegrableOnImRpowMulExpUnitStripOneLe
import Mathlib
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_7f.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitStripIntegralEqIteratedStatement
import Definitions.hex_33.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSumParsevalQExpansionHorizontalLineStatement
import Definitions.hex_0a.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_QExpansionPolyGrowthSummableContinuousStatement
import Definitions.hex_b3.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegrableOnImRpowMulExpUnitStripOneLeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane Complex MeasureTheory CongruenceSubgroup GlobalTheory.EisM UpperTheory.V.Af Filter Topology
open scoped MatrixGroups Real ComplexConjugate Manifold ModularForm
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.integrableOn_im_rpow_mul_exp_unitStrip_one_le : ∀ (r c : ℝ), 0 < c → IntegrableOn (fun τ : ℍ => τ.im ^ r * Real.exp (-c * τ.im)) {τ | τ ∈ strip ∧ 1 ≤ τ.im} := by sorry

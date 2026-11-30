-- Prove2me | Theorems.hex_cd.hex_74.Thm_GlobalTheory_T_integrableOn_im_rpow_unitStrip_below_one
-- name    : GlobalTheory.T.integrableOn_im_rpow_unitStrip_below_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T16:33:38.31514+00:00
-- url     : https://prove2.me/theorems/cd74c94e-4794-554e-b600-59581bcd6700
-- title:
--   T: integrable On im rpow unit Strip below one
-- statement:
--   The T construction uses the integrable On im rpow unit Strip below one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IntegrableOnImRpowUnitStripBelowOneStatement.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IntegrableOnImRpowUnitStripBelowOneStatement.lean#L13-L14

import Mathlib
import Definitions.hex_13.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegrableOnImRpowUnitStripBelowOne
import Mathlib
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_7f.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitStripIntegralEqIteratedStatement
import Definitions.hex_33.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSumParsevalQExpansionHorizontalLineStatement
import Definitions.hex_0a.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_QExpansionPolyGrowthSummableContinuousStatement
import Definitions.hex_e9.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegrableOnImRpowUnitStripBelowOneStatement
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

theorem GlobalTheory.T.integrableOn_im_rpow_unitStrip_below_one : ∀ (s : ℝ), 0 < s → IntegrableOn (fun τ : ℍ => τ.im ^ (s + 1)) {τ | τ ∈ strip ∧ τ.im < 1} := by sorry

-- Prove2me | Theorems.hex_4c.hex_63.Thm_GlobalTheory_T_integrableOn_sq_qExpansion_unitStrip_low
-- name    : GlobalTheory.T.integrableOn_sq_qExpansion_unitStrip_low
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T16:41:45.256267+00:00
-- url     : https://prove2.me/theorems/4c633e24-b824-560f-8ff0-3d90851f2158
-- title:
--   T: integrable On sq q Expansion unit Strip low
-- statement:
--   The T construction uses the integrable On sq q Expansion unit Strip low property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IntegrableOnSqQExpansionUnitStripLowStatement.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IntegrableOnSqQExpansionUnitStripLowStatement.lean#L13-L14

import Mathlib
import Definitions.hex_60.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegrableOnSqQExpansionUnitStripLow
import Mathlib
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_7f.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitStripIntegralEqIteratedStatement
import Definitions.hex_33.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSumParsevalQExpansionHorizontalLineStatement
import Definitions.hex_0a.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_QExpansionPolyGrowthSummableContinuousStatement
import Definitions.hex_e0.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegrableOnSqQExpansionUnitStripLowStatement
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

theorem GlobalTheory.T.integrableOn_sq_qExpansion_unitStrip_low : ∀ (e : ℕ) (b : ℕ → ℂ) (s : ℝ), 1 ≤ e → 0 < s → PolyB b → (Summable fun n : ℕ => ‖b n‖ ^ 2 / (n : ℝ) ^ (2 * (e : ℝ) - 1 + s)) → IntegrableOn (fun τ : ℍ => ‖qs b τ‖ ^ 2 * τ.im ^ (2 * (e : ℝ) + s)) {τ | τ ∈ strip ∧ τ.im < 1} := by sorry

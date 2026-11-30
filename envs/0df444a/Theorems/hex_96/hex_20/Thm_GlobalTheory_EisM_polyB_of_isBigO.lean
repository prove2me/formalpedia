-- Prove2me | Theorems.hex_96.hex_20.Thm_GlobalTheory_EisM_polyB_of_isBigO
-- name    : GlobalTheory.EisM.polyB_of_isBigO
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T15:56:13.485207+00:00
-- url     : https://prove2.me/theorems/96207392-ea04-5091-9ea6-3acbd7c93ded
-- title:
--   Eis M: poly B of is Big O
-- statement:
--   The Eis M construction uses the poly B of is Big O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/Gamma1CharElementary.lean#L23-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/Gamma1CharElementary.lean#L23-L44

import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_84.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Gamma1CharElementary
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
noncomputable section
open GlobalTheory GlobalTheory.EisM

theorem GlobalTheory.EisM.polyB_of_isBigO {a : ℕ → ℂ} {k : ℕ}
    (h : (fun n => a n) =O[atTop] fun n : ℕ => (n : ℝ) ^ k) : PolyB a := by sorry

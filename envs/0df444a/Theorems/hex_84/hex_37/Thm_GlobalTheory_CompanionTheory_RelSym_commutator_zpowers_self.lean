-- Prove2me | Theorems.hex_84.hex_37.Thm_GlobalTheory_CompanionTheory_RelSym_commutator_zpowers_self
-- name    : GlobalTheory.CompanionTheory.RelSym.commutator_zpowers_self
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:03:01.907541+00:00
-- url     : https://prove2.me/theorems/8437000a-9a0f-5aea-bfd2-4fbe58f2ee1c
-- title:
--   Rel Sym: commutator zpowers self
-- statement:
--   The Rel Sym construction uses the commutator zpowers self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RelationSymmetry.lean#L39-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RelationSymmetry.lean#L39-L46

import Mathlib
import Definitions.hex_2e.hex_cb.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_LocalGlobalOfIwahori
import Definitions.hex_ee.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TeichmullerInertiaLabelCondition
import Definitions.hex_8c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTameGenAtOfValuationSubring
import Definitions.hex_5c.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_WildPro
import Definitions.hex_fd.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelationSymmetry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RelSym
variable {G : Type*} [Group G]

theorem GlobalTheory.CompanionTheory.RelSym.commutator_zpowers_self (g : G) : ⁅Subgroup.zpowers g, Subgroup.zpowers g⁆ = ⊥ := by sorry

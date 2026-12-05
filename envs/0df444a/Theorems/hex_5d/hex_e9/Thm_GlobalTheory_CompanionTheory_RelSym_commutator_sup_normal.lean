-- Prove2me | Theorems.hex_5d.hex_e9.Thm_GlobalTheory_CompanionTheory_RelSym_commutator_sup_normal
-- name    : GlobalTheory.CompanionTheory.RelSym.commutator_sup_normal
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:03:03.482957+00:00
-- url     : https://prove2.me/theorems/5de93b54-a2f6-5c39-9121-ef60f1a1b8fe
-- title:
--   Rel Sym: commutator sup normal
-- statement:
--   The Rel Sym construction uses the commutator sup normal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RelationSymmetry.lean#L79-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RelationSymmetry.lean#L79-L89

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
open scoped commutatorElement
variable {G : Type*} [Group G]

theorem GlobalTheory.CompanionTheory.RelSym.commutator_sup_normal {C H H' : Subgroup G} [C.Normal] (h : ⁅H, H⁆ ≤ H' ⊔ C) :
    ⁅H ⊔ C, H ⊔ C⁆ ≤ H' ⊔ C := by sorry

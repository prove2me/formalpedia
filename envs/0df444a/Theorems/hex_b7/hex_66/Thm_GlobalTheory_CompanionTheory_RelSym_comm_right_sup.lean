-- Prove2me | Theorems.hex_b7.hex_66.Thm_GlobalTheory_CompanionTheory_RelSym_comm_right_sup
-- name    : GlobalTheory.CompanionTheory.RelSym.comm_right_sup
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:02:35.691092+00:00
-- url     : https://prove2.me/theorems/b7666c7e-efb4-58bd-8be6-c967fb3d6df8
-- title:
--   Rel Sym: comm right sup
-- statement:
--   The Rel Sym construction uses the comm right sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RelationSymmetry.lean#L32-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RelationSymmetry.lean#L32-L37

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

theorem GlobalTheory.CompanionTheory.RelSym.comm_right_sup {N : Subgroup G} [N.Normal] {A X Y : Subgroup G} (hX : ⁅A, X⁆ ≤ N)
    (hY : ⁅A, Y⁆ ≤ N) : ⁅A, X ⊔ Y⁆ ≤ N := by sorry

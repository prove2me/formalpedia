-- Prove2me | Theorems.hex_b7.hex_ec.Thm_GlobalTheory_CompanionTheory_RelSym_chain_nilpotent
-- name    : GlobalTheory.CompanionTheory.RelSym.chain_nilpotent
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:09:41.653919+00:00
-- url     : https://prove2.me/theorems/b7ec6d4b-f7aa-5d75-8116-52dedc6fcd8a
-- title:
--   Rel Sym: chain nilpotent
-- statement:
--   The Rel Sym construction uses the chain nilpotent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RelationSymmetry.lean#L48-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RelationSymmetry.lean#L48-L65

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

theorem GlobalTheory.CompanionTheory.RelSym.chain_nilpotent {Q : Type*} [Group Q] [Group.IsNilpotent Q] (C : Subgroup Q)
    (hC : ⁅C, C⁆ = ⊥) (R : Subgroup Q → Prop) (h0 : R ⊤)
    (hs : ∀ D D' : Subgroup Q, R D → C ≤ D' → D' ≤ D → ⁅D, D⁆ ≤ D' → R D') : R C := by sorry

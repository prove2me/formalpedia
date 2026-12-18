-- Prove2me | Theorems.hex_85.hex_14.Thm_P2M_UpperTheory_TNZ_Grp_Subquotient__wellFoundedGT_of_finiteLength_3c15db72969a
-- name    : P2M_UpperTheory_TNZ_Grp_Subquotient__wellFoundedGT_of_finiteLength_3c15db72969a
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T11:42:33.671267+00:00
-- url     : https://prove2.me/theorems/8514ff5c-169e-582a-a1f1-0ea394a6e81c
-- title:
--   P2 M Upper Theory TNZ Grp Subquotient  well Founded GT of finite Length 3c15db72969a: P2 M Upper Theory TNZ Grp Subquotient  well Founded GT of finite Length 3c15db72969a
-- statement:
--   The P2 M Upper Theory TNZ Grp Subquotient  well Founded GT of finite Length 3c15db72969a construction uses the P2 M Upper Theory TNZ Grp Subquotient  well Founded GT of finite Length 3c15db72969a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/Subquotient2.lean#L14-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/Subquotient2.lean#L14-L18

import Definitions.hex_ec.hex_7b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_CJDefs
import Definitions.hex_84.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NontrivialOfIrreducible
import Definitions.hex_56.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_Subquotient2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
open UpperTheory UpperTheory.TNZ UpperTheory.TNZ.Grp UpperTheory.TNZ.Grp.Subquotient₂
variable {F H V : Type} [Field F] [Group H] [AddCommGroup V] [Module F V]

theorem P2M_UpperTheory_TNZ_Grp_Subquotient__wellFoundedGT_of_finiteLength_3c15db72969a {ρ : Representation F H V} (h : HasFiniteLength ρ) :
    WellFoundedGT (Subrepresentation ρ) := by sorry

alias «UpperTheory».«TNZ».«Grp».«Subquotient₂».«wellFoundedGT_of_finiteLength» := P2M_UpperTheory_TNZ_Grp_Subquotient__wellFoundedGT_of_finiteLength_3c15db72969a

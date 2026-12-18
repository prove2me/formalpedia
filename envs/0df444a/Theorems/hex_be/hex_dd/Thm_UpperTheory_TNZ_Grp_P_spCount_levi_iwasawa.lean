-- Prove2me | Theorems.hex_be.hex_dd.Thm_UpperTheory_TNZ_Grp_P_spCount_levi_iwasawa
-- name    : UpperTheory.TNZ.Grp.P_spCount.levi_iwasawa
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T11:51:49.693627+00:00
-- url     : https://prove2.me/theorems/bedd93d6-daa8-5d98-87a1-56ff9e354627
-- title:
--   P sp Count: levi iwasawa
-- statement:
--   The P sp Count construction uses the levi iwasawa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PSpCount.lean#L141-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PSpCount.lean#L141-L148

import Definitions.hex_5d.hex_05.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroBasicTwistOfSpecialForm
import Definitions.hex_07.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsIrreducibleIffOfLinearEquiv
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_a5.hex_29.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PSpCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
open UpperTheory UpperTheory.TNZ UpperTheory.TNZ.Grp UpperTheory.TNZ.Grp.P_spCount
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem UpperTheory.TNZ.Grp.P_spCount.levi_iwasawa {A B : Type} [Fintype A] [Fintype B] [LinearOrder B] {m : A → Type}
    [∀ a, Fintype (m a)] [∀ a, DecidableEq (m a)] {c : A → B → Type} [∀ a j, Fintype (c a j)]
    [∀ a j, DecidableEq (c a j)] (g : ∀ a, (Σ j, c a j) ≃ m a) (x : Levi k m) :
    ∃ p ∈ relParab k g, ∃ w ∈ leviK k m, x = p * w := by sorry

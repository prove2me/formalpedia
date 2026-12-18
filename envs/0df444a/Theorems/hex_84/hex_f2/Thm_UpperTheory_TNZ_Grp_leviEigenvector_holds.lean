-- Prove2me | Theorems.hex_84.hex_f2.Thm_UpperTheory_TNZ_Grp_leviEigenvector_holds
-- name    : UpperTheory.TNZ.Grp.leviEigenvector_holds
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T10:17:13.079389+00:00
-- url     : https://prove2.me/theorems/84f22f51-370c-54a9-8a55-580396d5ba86
-- title:
--   Grp: levi Eigenvector holds
-- statement:
--   The Grp construction uses the levi Eigenvector holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/LeviEigenvectorMembership.lean#L63-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/LeviEigenvectorMembership.lean#L63-L66

import Definitions.hex_99.hex_66.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroLeviEigenvectorExists
import Definitions.hex_2c.hex_98.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_LeviEigenvectorMembership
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
open UpperTheory UpperTheory.TNZ UpperTheory.TNZ.Grp

theorem UpperTheory.TNZ.Grp.leviEigenvector_holds {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    {n : ℕ} (G : Grp k n) : NonzeroLeviEigenvectorExists G := by sorry

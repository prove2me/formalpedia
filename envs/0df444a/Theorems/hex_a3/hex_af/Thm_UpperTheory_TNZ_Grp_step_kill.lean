-- Prove2me | Theorems.hex_a3.hex_af.Thm_UpperTheory_TNZ_Grp_step_kill
-- name    : UpperTheory.TNZ.Grp.step_kill
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T09:58:46.338924+00:00
-- url     : https://prove2.me/theorems/a3af0bcd-7279-5f43-b5d8-bb543b47ba9d
-- title:
--   Grp: step kill
-- statement:
--   The Grp construction uses the step kill property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PKill.lean#L57-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PKill.lean#L57-L59

import Definitions.hex_99.hex_66.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroLeviEigenvectorExists
import Definitions.hex_8f.hex_c4.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PKill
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
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n : ℕ} (G : Grp k n)

theorem UpperTheory.TNZ.Grp.step_kill : G.AnnihilationProp := by sorry

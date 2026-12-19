-- Prove2me | Theorems.hex_5c.hex_2b.Thm_UpperTheory_TNZ_Grp_step_spTop
-- name    : UpperTheory.TNZ.Grp.step_spTop
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T11:25:43.756882+00:00
-- url     : https://prove2.me/theorems/5c2bd39d-03a3-5aa7-ba8c-18efa85b69a6
-- title:
--   Grp: step sp Top
-- statement:
--   The Grp construction uses the step sp Top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PSpTop.lean#L36-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PSpTop.lean#L36-L61

import Definitions.hex_5d.hex_05.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroBasicTwistOfSpecialForm
import Definitions.hex_57.hex_d1.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PSpTop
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
open UpperTheory.TNZ.Grp
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}

theorem UpperTheory.TNZ.Grp.step_spTop (G : Grp k n) : G.NonzeroTopOfSpecialForm := by sorry

-- Prove2me | Theorems.hex_64.hex_50.Thm_UpperTheory_TNZ_Grp_step_spTwBasic
-- name    : UpperTheory.TNZ.Grp.step_spTwBasic
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T11:25:06.581734+00:00
-- url     : https://prove2.me/theorems/6450e8ab-7541-532a-a7c9-ed00c8822353
-- title:
--   Grp: step sp Tw Basic
-- statement:
--   The Grp construction uses the step sp Tw Basic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PSpTwBasic.lean#L26-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PSpTwBasic.lean#L26-L31

import Definitions.hex_5d.hex_05.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroBasicTwistOfSpecialForm
import Definitions.hex_cd.hex_8f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PSpTwBasic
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
open UpperTheory UpperTheory.TNZ UpperTheory.TNZ.Grp

theorem UpperTheory.TNZ.Grp.step_spTwBasic {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    {n : ℕ} (G : Grp k n) : G.NonzeroBasicTwistOfSpecialForm := by sorry

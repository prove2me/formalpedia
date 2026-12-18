-- Prove2me | Theorems.hex_77.hex_b6.Thm_UpperTheory_TNZ_Grp_step_spLift
-- name    : UpperTheory.TNZ.Grp.step_spLift
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T11:01:15.118881+00:00
-- url     : https://prove2.me/theorems/77b6a69a-6249-57d6-b010-07e0f0199f87
-- title:
--   Grp: step sp Lift
-- statement:
--   The Grp construction uses the step sp Lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PSpLift.lean#L27-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PSpLift.lean#L27-L45

import Definitions.hex_5d.hex_05.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroBasicTwistOfSpecialForm
import Definitions.hex_14.hex_aa.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IsSmooth
import Definitions.hex_c8.hex_e3.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PSpLift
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

theorem UpperTheory.TNZ.Grp.step_spLift {n : ℕ} (G : Grp k n) : G.SpecialLiftProp := by sorry

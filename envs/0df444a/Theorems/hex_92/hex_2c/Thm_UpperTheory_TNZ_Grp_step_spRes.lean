-- Prove2me | Theorems.hex_92.hex_2c.Thm_UpperTheory_TNZ_Grp_step_spRes
-- name    : UpperTheory.TNZ.Grp.step_spRes
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T11:03:06.263776+00:00
-- url     : https://prove2.me/theorems/922c6289-74ed-50a6-8c37-204d14b5a883
-- title:
--   Grp: step sp Res
-- statement:
--   The Grp construction uses the step sp Res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PSpRes.lean#L26-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PSpRes.lean#L26-L32

import Definitions.hex_5d.hex_05.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroBasicTwistOfSpecialForm
import Definitions.hex_08.hex_49.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PSpRes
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
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n : ℕ} (G : _root_.UpperTheory.TNZ.Grp k n)
open P_spRes

theorem UpperTheory.TNZ.Grp.step_spRes : G.SpecialRestrictionProp := by sorry

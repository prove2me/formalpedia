-- Prove2me | Theorems.hex_4c.hex_0c.Thm_UpperTheory_TNZ_Grp_step_Jone
-- name    : UpperTheory.TNZ.Grp.step_Jone
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T10:13:03.018656+00:00
-- url     : https://prove2.me/theorems/4c0c52f5-8ce3-51c3-b3e6-e598f6126aa4
-- title:
--   Grp: step Jone
-- statement:
--   The Grp construction uses the step Jone property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PJone.lean#L22-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PJone.lean#L22-L30

import Definitions.hex_99.hex_66.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroLeviEigenvectorExists
import Definitions.hex_f9.hex_ce.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PJone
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
open UpperTheory UpperTheory.TNZ
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
open UpperTheory.TNZ.Grp

theorem UpperTheory.TNZ.Grp.step_Jone {n : ℕ} (G : Grp k n) : G.JacquetOneProp := by sorry

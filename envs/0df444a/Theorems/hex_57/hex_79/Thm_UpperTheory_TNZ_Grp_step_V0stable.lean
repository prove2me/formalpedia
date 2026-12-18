-- Prove2me | Theorems.hex_57.hex_79.Thm_UpperTheory_TNZ_Grp_step_V0stable
-- name    : UpperTheory.TNZ.Grp.step_V0stable
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T10:10:02.574175+00:00
-- url     : https://prove2.me/theorems/57792efb-d21f-5967-af44-5cc69e377e32
-- title:
--   Grp: step V0stable
-- statement:
--   The Grp construction uses the step V0stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/StepV0Stable.lean#L57-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/StepV0Stable.lean#L57-L76

import Definitions.hex_99.hex_66.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroLeviEigenvectorExists
import Definitions.hex_15.hex_95.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_StepV0Stable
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
open UpperTheory.TNZ.Grp

theorem UpperTheory.TNZ.Grp.step_V0stable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    {n : ℕ} (G : Grp k n) : FixedSubspaceStableProp G := by sorry

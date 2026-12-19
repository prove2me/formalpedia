-- Prove2me | Theorems.hex_b4.hex_4c.Thm_UpperTheory_TNZ_Grp_step_ccBound
-- name    : UpperTheory.TNZ.Grp.step_ccBound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T10:53:46.777485+00:00
-- url     : https://prove2.me/theorems/b44cf219-0c6d-5357-bc98-7dd5272879b3
-- title:
--   Grp: step cc Bound
-- statement:
--   The Grp construction uses the step cc Bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/CharacterConductorBound.lean#L98-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/CharacterConductorBound.lean#L98-L109

import Definitions.hex_99.hex_66.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroLeviEigenvectorExists
import Definitions.hex_9f.hex_61.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_CharacterConductorBound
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

theorem UpperTheory.TNZ.Grp.step_ccBound {n : ℕ} (G : Grp k n) : CompactConductorBoundProp G := by sorry

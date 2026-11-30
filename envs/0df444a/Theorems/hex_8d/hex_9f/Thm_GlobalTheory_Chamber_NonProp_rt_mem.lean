-- Prove2me | Theorems.hex_8d.hex_9f.Thm_GlobalTheory_Chamber_NonProp_rt_mem
-- name    : GlobalTheory.Chamber.NonProp.rt_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T09:57:38.474809+00:00
-- url     : https://prove2.me/theorems/8d9f84a7-f357-57c7-b509-c67b942431fc
-- title:
--   Non Prop: rt mem
-- statement:
--   The Non Prop construction uses the rt mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RootsWeightsPairwiseIndependent.lean#L27-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RootsWeightsPairwiseIndependent.lean#L27-L28

import Mathlib
import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
import Definitions.hex_0e.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RootsWeightsPairwiseIndependent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Chamber
open scoped InnerProductSpace ContDiff Classical
noncomputable section
open GlobalTheory GlobalTheory.Chamber GlobalTheory.Chamber.NonProp
variable {k : ℕ}

theorem GlobalTheory.Chamber.NonProp.rt_mem {S : Finset (SV k)} {u : SV k} (hu : u ∈ S) : rt S u ∈ aP S := by sorry

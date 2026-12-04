-- Prove2me | Theorems.hex_af.hex_49.Thm_GroundTheory_ProfCoh_IdeleLimit_mem_range_diag_iff
-- name    : GroundTheory.ProfCoh.IdeleLimit.mem_range_diag_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:43:30.936621+00:00
-- url     : https://prove2.me/theorems/af49bd79-9b78-57f5-b289-21cf88b27122
-- title:
--   Idele Limit: mem range diag iff
-- statement:
--   The Idele Limit construction uses the mem range diag iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/IdeleLimits/Sequence.lean#L105-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/IdeleLimits/Sequence.lean#L105-L118

import Mathlib
import Definitions.hex_96.hex_57.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_SmulOfEqOfMemFixingSubgroup
import Definitions.hex_72.hex_8f.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_Sequence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open NumberField IntermediateField GroundTheory.Global FiniteSubfield
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.ProfCoh.IdeleLimit

theorem GroundTheory.ProfCoh.IdeleLimit.mem_range_diag_iff (z : IdeleLimit) : z ∈ diag.range ↔ toClassLimit z = 1 := by sorry

-- Prove2me | Theorems.hex_4c.hex_2a.Thm_GroundTheory_ProfCoh_IdeleLimit_toClassLimit_diag
-- name    : GroundTheory.ProfCoh.IdeleLimit.toClassLimit_diag
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:29:36.299736+00:00
-- url     : https://prove2.me/theorems/4c2a97d0-ec5b-5968-84f2-506ca1440a3d
-- title:
--   Idele Limit: to Class Limit diag
-- statement:
--   The Idele Limit construction uses the to Class Limit diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/IdeleLimits/Sequence.lean#L100-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/IdeleLimits/Sequence.lean#L100-L103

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

theorem GroundTheory.ProfCoh.IdeleLimit.toClassLimit_diag (a : ℚ̄ˣ) : toClassLimit (diag a) = 1 := by sorry

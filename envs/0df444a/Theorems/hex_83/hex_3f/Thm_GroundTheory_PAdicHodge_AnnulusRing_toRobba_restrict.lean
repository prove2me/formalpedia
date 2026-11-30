-- Prove2me | Theorems.hex_83.hex_3f.Thm_GroundTheory_PAdicHodge_AnnulusRing_toRobba_restrict
-- name    : GroundTheory.PAdicHodge.AnnulusRing.toRobba_restrict
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:51:19.684877+00:00
-- url     : https://prove2.me/theorems/833fe88f-a336-41e6-b8df-a08027c9ca79
-- title:
--   Annulus Ring: to Robba restrict
-- statement:
--   The Annulus Ring construction uses the to Robba restrict property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/HighIndexSingleZeroOne.lean#L253-L254
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/HighIndexSingleZeroOne.lean#L253-L254

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Laurent
set_option linter.unusedSectionVars false
variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable {K}
open GroundTheory.PAdicHodge.AnnulusRing
variable {r : ℝ} [Fact (r < 1)]

theorem GroundTheory.PAdicHodge.AnnulusRing.toRobba_restrict {s : ℝ} [Fact (s < 1)] (hrs : r ≤ s) (f : AnnulusRing.halfOpen K r) :
    toRobba (restrict (J := Set.Ico s 1) (Set.Ico_subset_Ico_left hrs) f) = toRobba f := by sorry

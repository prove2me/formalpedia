-- Prove2me | Theorems.hex_a8.hex_3e.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_splitS
-- name    : GroundTheory.PAdicHodge.TeichLift.coeff_splitS
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:13:17.205922+00:00
-- url     : https://prove2.me/theorems/a83e012c-fd10-4c92-860c-3240368c89ee
-- title:
--   Teich Lift: coeff split S
-- statement:
--   The Teich Lift construction uses the coeff split S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMSplit.lean#L42-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMSplit.lean#L42-L44

import Mathlib
import Definitions.hex_60.hex_9e.Def_GroundTheory_PAdicHodge_ExtRobbaDMLinear
import Definitions.hex_d4.hex_86.Def_GroundTheory_PAdicHodge_ExtRobbaDMSplit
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
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open Laurent Filter Topology
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)

theorem GroundTheory.PAdicHodge.TeichLift.coeff_splitS (θ : ℝ) (x : Γ) (n : ℕ) :
    T.coeff (T.splitS θ x) n = if ‖T.coeff x n‖ < θ then T.coeff x n else 0 := by sorry

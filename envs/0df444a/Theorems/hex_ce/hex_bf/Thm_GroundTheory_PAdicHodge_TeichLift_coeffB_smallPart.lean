-- Prove2me | Theorems.hex_ce.hex_bf.Thm_GroundTheory_PAdicHodge_TeichLift_coeffB_smallPart
-- name    : GroundTheory.PAdicHodge.TeichLift.coeffB_smallPart
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:04:13.233871+00:00
-- url     : https://prove2.me/theorems/cebf7c25-80c8-537c-b50c-20bfa52bde1e
-- title:
--   Teich Lift: coeff B small Part
-- statement:
--   The Teich Lift construction uses the coeff B small Part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMSplit.lean#L84-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMSplit.lean#L84-L91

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

theorem GroundTheory.PAdicHodge.TeichLift.coeffB_smallPart (θ : ℝ) (hθ : 0 < θ) (b : T.B) (n : ℤ) :
    T.coeffB (T.smallPart θ b) n = if ‖T.coeffB b n‖ < θ then T.coeffB b n else 0 := by sorry

-- Prove2me | Theorems.hex_55.hex_8c.Thm_GroundTheory_PAdicHodge_TeichLift_norm_coeffB_bigPart_le
-- name    : GroundTheory.PAdicHodge.TeichLift.norm_coeffB_bigPart_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:27:02.540527+00:00
-- url     : https://prove2.me/theorems/558cde49-5ab0-5291-a3ea-5830d8f23cb9
-- title:
--   Teich Lift: norm coeff B big Part le
-- statement:
--   The Teich Lift construction uses the norm coeff B big Part le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMSplit.lean#L127-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMSplit.lean#L127-L129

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

theorem GroundTheory.PAdicHodge.TeichLift.norm_coeffB_bigPart_le (θ : ℝ) (b : T.B) (n : ℤ) :
    ‖T.coeffB (T.bigPart θ b) n‖ ≤ ‖T.coeffB b n‖ := by sorry

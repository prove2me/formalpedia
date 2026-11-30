-- Prove2me | Theorems.hex_64.hex_b5.Thm_GroundTheory_PAdicHodge_TeichLift_coeffB_bigPart_eq_zero_or
-- name    : GroundTheory.PAdicHodge.TeichLift.coeffB_bigPart_eq_zero_or
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:12:06.508801+00:00
-- url     : https://prove2.me/theorems/64b55e2d-c288-4ec8-b563-8d74c13fa66b
-- title:
--   Teich Lift: coeff B big Part eq zero or
-- statement:
--   The Teich Lift construction uses the coeff B big Part eq zero or property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMSplit.lean#L137-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMSplit.lean#L137-L141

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

theorem GroundTheory.PAdicHodge.TeichLift.coeffB_bigPart_eq_zero_or (θ : ℝ) (b : T.B) (n : ℤ) :
    T.coeffB (T.bigPart θ b) n = 0 ∨ θ ≤ ‖T.coeffB (T.bigPart θ b) n‖ := by sorry

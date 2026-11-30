-- Prove2me | Theorems.hex_c7.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_prefixLe_of_weight
-- name    : GroundTheory.PAdicHodge.TeichLift.prefixLe_of_weight
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:10:55.059021+00:00
-- url     : https://prove2.me/theorems/c7680268-3488-4b41-9b76-05c9a2946215
-- title:
--   Teich Lift: prefix Le of weight
-- statement:
--   The Teich Lift construction uses the prefix Le of weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaLimit.lean#L174-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaLimit.lean#L174-L179

import Mathlib
import Definitions.hex_4a.hex_d7.Def_GroundTheory_PAdicHodge_ExtRobbaBounded
import Definitions.hex_4c.hex_ee.Def_GroundTheory_PAdicHodge_ExtRobbaLimit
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
open Laurent Filter Topology
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
variable [CompleteSpace L]
omit [CompleteSpace L]

theorem GroundTheory.PAdicHodge.TeichLift.prefixLe_of_weight {y : Γ} {ρ M : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (h : ∀ m : ℕ, ‖T.coeff y m‖ * ρ ^ m ≤ M) (j : ℕ) : T.PrefixLe y j (M / ρ ^ j) := by sorry

-- Prove2me | Theorems.hex_d3.hex_10.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_exists_eq_zpow_mul_of_fixed
-- name    : GroundTheory.PAdicHodge.TeichLift.TeichFrob.exists_eq_zpow_mul_of_fixed
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:18:45.303322+00:00
-- url     : https://prove2.me/theorems/d31091a1-7603-5db3-afe6-76b7a08caeee
-- title:
--   Teich Frob: exists eq zpow mul of fixed
-- statement:
--   The Teich Frob construction uses the exists eq zpow mul of fixed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeDescentFixed.lean#L123-L327
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeDescentFixed.lean#L123-L327

import Mathlib
import Definitions.hex_98.hex_fc.Def_GroundTheory_PAdicHodge_SlopeDescentBounded
import Definitions.hex_97.hex_f2.Def_GroundTheory_PAdicHodge_ExtRobbaFixedBridge
import Definitions.hex_cc.hex_73.Def_GroundTheory_PAdicHodge_ExtRobbaFixedUnif
import Definitions.hex_c4.hex_36.Def_GroundTheory_PAdicHodge_SlopeDescentFixed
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
open Laurent Filter Topology UniformSpace
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
open GroundTheory.PAdicHodge.TeichLift.TeichFrob
variable (F : T.TeichFrob)

theorem GroundTheory.PAdicHodge.TeichLift.TeichFrob.exists_eq_zpow_mul_of_fixed [CompleteSpace L] (ha : 0 < F.a) {z : Γ} (hz : z ∈ T.int)
    (hz1 : ‖T.red z‖ = 1) (hzφ : F.φ (T.π * z) = T.π * z) {x : T.RobbaTilde} (hx0 : x ≠ 0)
    (hx : F.tildeFrob x = x) :
    ∃ (c : ℤ) (u : Γ), u ∈ T.int ∧ ‖T.red u‖ = 1 ∧ F.φ u = u ∧
      ∃ h : T.ConvAll ((T.πB * algebraMap Γ T.B z) ^ c * algebraMap Γ T.B u),
        x = T.tildeOf _ h := by sorry

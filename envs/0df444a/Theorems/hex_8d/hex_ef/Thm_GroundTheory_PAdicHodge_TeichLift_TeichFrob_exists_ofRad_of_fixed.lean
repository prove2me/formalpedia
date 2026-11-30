-- Prove2me | Theorems.hex_8d.hex_ef.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_exists_ofRad_of_fixed
-- name    : GroundTheory.PAdicHodge.TeichLift.TeichFrob.exists_ofRad_of_fixed
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:50:53.465532+00:00
-- url     : https://prove2.me/theorems/8def2832-2187-5632-a653-2487c627fa93
-- title:
--   Teich Frob: exists of Rad of fixed
-- statement:
--   The Teich Frob construction uses the exists of Rad of fixed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeDescentFixed.lean#L98-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeDescentFixed.lean#L98-L103

import Mathlib
import Definitions.hex_98.hex_fc.Def_GroundTheory_PAdicHodge_SlopeDescentBounded
import Definitions.hex_97.hex_f2.Def_GroundTheory_PAdicHodge_ExtRobbaFixedBridge
import Definitions.hex_cc.hex_73.Def_GroundTheory_PAdicHodge_ExtRobbaFixedUnif
import Definitions.hex_c4.hex_36.Def_GroundTheory_PAdicHodge_SlopeDescentFixed
import Theorems.hex_b6.hex_6f.Thm_GroundTheory_PAdicHodge_TeichLift_HasSum_extFrob
import Theorems.hex_d1.hex_85.Thm_GroundTheory_PAdicHodge_TeichLift_HasSum_res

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

theorem GroundTheory.PAdicHodge.TeichLift.TeichFrob.exists_ofRad_of_fixed {x : T.RobbaTilde} (hx : F.tildeFrob x = x) :
    ∃ σ : Set.Ioo (0 : ℝ) 1, ∃ x₀ : T.RobbaExt σ, T.ofRad σ x₀ = x ∧
      F.extFrob σ x₀ = T.res (F.powRadius_le_self σ) x₀ := by sorry

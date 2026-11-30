-- Prove2me | Theorems.hex_a4.hex_e2.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_tildeFrob_econToTilde
-- name    : GroundTheory.PAdicHodge.TeichLift.TeichFrob.tildeFrob_econToTilde
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:51:04.075321+00:00
-- url     : https://prove2.me/theorems/a4e2409d-91f3-5198-a0d7-03fe33e80274
-- title:
--   Teich Frob: tilde Frob econ To Tilde
-- statement:
--   The Teich Frob construction uses the tilde Frob econ To Tilde property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeDescentFixed.lean#L114-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeDescentFixed.lean#L114-L121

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

theorem GroundTheory.PAdicHodge.TeichLift.TeichFrob.tildeFrob_econToTilde (σ : Set.Ioo (0 : ℝ) 1) {b : T.B} (hb : b ∈ T.Econ σ) :
    F.tildeFrob (T.econToTilde σ ⟨b, hb⟩) =
      T.econToTilde (F.powRadius σ) ⟨F.toB b, F.toB_mem_Econ_iff.2 hb⟩ := by sorry

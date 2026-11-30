-- Prove2me | Theorems.hex_5b.hex_ad.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_exists_eigenvector
-- name    : GroundTheory.PAdicHodge.TeichLift.TeichFrob.exists_eigenvector
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:20:09.134187+00:00
-- url     : https://prove2.me/theorems/5bad6a64-ae64-59dd-9948-53422c46b068
-- title:
--   Teich Frob: exists eigenvector
-- statement:
--   The Teich Frob construction uses the exists eigenvector property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaEigen.lean#L584-L614
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaEigen.lean#L584-L614

import Mathlib
import Definitions.hex_c0.hex_3d.Def_GroundTheory_PAdicHodge_ExtRobbaEigenStep
import Definitions.hex_31.hex_0f.Def_GroundTheory_PAdicHodge_ExtRobbaEigen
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
open Laurent Filter Topology UniformSpace
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
open GroundTheory.PAdicHodge.TeichLift.TeichFrob
variable {F : T.TeichFrob} {n : ℕ}
variable (F)

theorem GroundTheory.PAdicHodge.TeichLift.TeichFrob.exists_eigenvector (ha : 0 < F.a) (hn : 0 < n) (A : Matrix.GeneralLinearGroup (Fin n) T.RobbaTilde) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ v : Fin n → T.RobbaTilde, v ≠ 0 ∧
      (A : Matrix (Fin n) (Fin n) T.RobbaTilde).mulVec (fun i => F.tildeFrob (v i)) =
        T.πTilde ^ N • v := by sorry

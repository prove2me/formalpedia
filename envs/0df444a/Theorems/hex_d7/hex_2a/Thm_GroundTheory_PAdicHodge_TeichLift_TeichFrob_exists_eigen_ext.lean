-- Prove2me | Theorems.hex_d7.hex_2a.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_exists_eigen_ext
-- name    : GroundTheory.PAdicHodge.TeichLift.TeichFrob.exists_eigen_ext
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:50:27.144159+00:00
-- url     : https://prove2.me/theorems/d72adf9e-79af-5c8e-aa7c-e9c2fd8f9442
-- title:
--   Teich Frob: exists eigen ext
-- statement:
--   The Teich Frob construction uses the exists eigen ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaEigen.lean#L521-L580
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaEigen.lean#L521-L580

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

theorem GroundTheory.PAdicHodge.TeichLift.TeichFrob.exists_eigen_ext (ha : 0 < F.a) {ρ : Set.Ioo (0 : ℝ) 1}
    (A A' : Matrix (Fin n) (Fin n) (T.RobbaExt ρ)) (hAA : A * A' = 1) (hn : 0 < n) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ v : Fin n → T.RobbaExt ρ, v ≠ 0 ∧
      ∀ i, ∑ j, T.res (F.powRadius_le_self ρ) (A i j) * F.extFrob ρ (v j) =
        T.piE (F.powRadius ρ) ^ N * T.res (F.powRadius_le_self ρ) (v i) := by sorry

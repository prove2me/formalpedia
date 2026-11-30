-- Prove2me | Theorems.hex_6e.hex_36.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_exists_start
-- name    : GroundTheory.PAdicHodge.TeichLift.TeichFrob.exists_start
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:50:28.446347+00:00
-- url     : https://prove2.me/theorems/6e36ef4c-19be-594c-bb75-871bed749e00
-- title:
--   Teich Frob: exists start
-- statement:
--   The Teich Frob construction uses the exists start property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaEigen.lean#L57-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaEigen.lean#L57-L187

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

theorem GroundTheory.PAdicHodge.TeichLift.TeichFrob.exists_start (ha : 0 < F.a) {ρ : Set.Ioo (0 : ℝ) 1}
    (A A' : Matrix (Fin n) (Fin n) (T.RobbaExt ρ)) (hAA : A * A' = 1) (N : ℕ) {C : ℝ} (hC : 1 ≤ C)
    (hAσ : ∀ i j, T.extNorm ρ (F.radPow ρ) (A i j) ≤ C)
    (hA'σ : ∀ i j, T.extNorm ρ (F.radPow ρ) (A' i j) ≤ C)
    (hA'σ2 : ∀ i j, T.extNorm ρ (F.radPow2 ρ) (A' i j) ≤ C)
    (hN : 8 * 2 ^ p ^ F.a * C ^ 2 * (F.powRadius ρ : ℝ) ^ (N * (p ^ F.a - 1)) ≤ 1) (i0 : Fin n) :
    ∃ (U : ℕ → Fin n → T.RobbaExt ρ) (e : ℕ → Fin n → T.RobbaExt (F.powRadius ρ)) (c : L),
      0 < ‖c‖ ∧
      (∀ J, T.extNorm ρ (F.radPow ρ) (U J i0 - T.ofAll _ (convAll_algebraMap_teich c) ρ) ≤ ‖c‖ / 2) ∧
      (∀ J, twistDiff (F := F) A N (U J) = e J) ∧
      (∀ J i, T.extNorm (F.powRadius ρ) (topRad _) (e J i) ≤ ‖c‖ / 2 / 2 ^ J) ∧
      (∀ J K, J ≤ K → ∀ i, T.extNorm ρ (F.radPow ρ) (U J i - U K i) ≤ ‖c‖ / 2 / 2 ^ J ∧
        T.extNorm ρ (topRad ρ) (U J i - U K i) ^ p ^ F.a ≤ C * (‖c‖ / 2 / 2 ^ J)) := by sorry

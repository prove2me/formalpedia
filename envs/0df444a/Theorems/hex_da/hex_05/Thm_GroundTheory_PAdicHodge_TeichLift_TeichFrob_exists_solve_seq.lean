-- Prove2me | Theorems.hex_da.hex_05.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_exists_solve_seq
-- name    : GroundTheory.PAdicHodge.TeichLift.TeichFrob.exists_solve_seq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:50:31.305287+00:00
-- url     : https://prove2.me/theorems/da056b5b-b46c-5fd8-b588-3c7411e8259d
-- title:
--   Teich Frob: exists solve seq
-- statement:
--   The Teich Frob construction uses the exists solve seq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaEigenStep.lean#L391-L435
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaEigenStep.lean#L391-L435

import Mathlib
import Definitions.hex_ac.hex_9c.Def_GroundTheory_PAdicHodge_ExtRobbaEigenGlue
import Definitions.hex_c0.hex_3d.Def_GroundTheory_PAdicHodge_ExtRobbaEigenStep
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
variable {F : T.TeichFrob} {n : ℕ}

theorem GroundTheory.PAdicHodge.TeichLift.TeichFrob.exists_solve_seq (ha : 0 < F.a) {ρ : Set.Ioo (0 : ℝ) 1}
    (A A' : Matrix (Fin n) (Fin n) (T.RobbaExt ρ)) (hAA : A * A' = 1) (N : ℕ) {C : ℝ} (hC : 1 ≤ C)
    (hAσ : ∀ i j, T.extNorm ρ (F.radPow ρ) (A i j) ≤ C)
    (hA'σ : ∀ i j, T.extNorm ρ (F.radPow ρ) (A' i j) ≤ C)
    (hA'σ2 : ∀ i j, T.extNorm ρ (F.radPow2 ρ) (A' i j) ≤ C)
    (hN : 8 * 2 ^ p ^ F.a * C ^ 2 * (F.powRadius ρ : ℝ) ^ (N * (p ^ F.a - 1)) ≤ 1)
    (e0 : Fin n → T.RobbaExt (F.powRadius ρ)) {E : ℝ} (hE : 0 < E)
    (he0 : ∀ i, T.extNorm (F.powRadius ρ) (topRad _) (e0 i) ≤ E) :
    ∃ (e : ℕ → Fin n → T.RobbaExt (F.powRadius ρ)) (z : ℕ → Fin n → T.RobbaExt ρ), e 0 = e0 ∧
      (∀ j, e (j + 1) = e j - (F.twistFrob A N ρ (F.powRadius_le_self ρ) (z j) -
        fun i => T.res (F.powRadius_le_self ρ) (z j i))) ∧
      (∀ j i, T.extNorm (F.powRadius ρ) (topRad _) (e j i) ≤ E / 2 ^ j) ∧
      (∀ j i, T.extNorm ρ (F.radPow ρ) (z j i) ≤ E / 2 ^ j) ∧
      (∀ j i, T.extNorm ρ (topRad ρ) (z j i) ^ p ^ F.a ≤ C * (E / 2 ^ j)) := by sorry

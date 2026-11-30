-- Prove2me | Theorems.hex_65.hex_95.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_extNorm_twistFrob_le
-- name    : GroundTheory.PAdicHodge.TeichLift.TeichFrob.extNorm_twistFrob_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:33:46.907026+00:00
-- url     : https://prove2.me/theorems/65954f03-991a-5277-a456-d244c9652814
-- title:
--   Teich Frob: ext Norm twist Frob le
-- statement:
--   The Teich Frob construction uses the ext Norm twist Frob le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaEigenStep.lean#L105-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaEigenStep.lean#L105-L116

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
variable (F : T.TeichFrob) {n : ℕ}
variable {F}
variable {ρ : Set.Ioo (0 : ℝ) 1} (A : Matrix (Fin n) (Fin n) (T.RobbaExt ρ)) (N : ℕ)

theorem GroundTheory.PAdicHodge.TeichLift.TeichFrob.extNorm_twistFrob_le {τ : Set.Ioo (0 : ℝ) 1}
    (hτ : ((F.powRadius τ : Set.Ioo (0 : ℝ) 1) : ℝ) ≤ ρ) (w : Fin n → T.RobbaExt τ)
    (r : Set.Ioc (0 : ℝ) τ) {K M : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hA : ∀ i j, T.extNorm ρ ⟨_, (F.powRad r).2.1, (F.powRad r).2.2.trans hτ⟩ (A i j) ≤ K)
    (hw : ∀ j, T.extNorm τ r (w j) ^ p ^ F.a ≤ M) (i : Fin n) :
    T.extNorm (F.powRadius τ) (F.powRad r) (F.twistFrob A N τ hτ w i) ≤
      (((r : ℝ) ^ p ^ F.a) ^ N)⁻¹ * (K * M) := by sorry

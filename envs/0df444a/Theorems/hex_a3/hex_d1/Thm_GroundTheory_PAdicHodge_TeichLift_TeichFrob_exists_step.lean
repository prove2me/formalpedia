-- Prove2me | Theorems.hex_a3.hex_d1.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_exists_step
-- name    : GroundTheory.PAdicHodge.TeichLift.TeichFrob.exists_step
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:53:05.704426+00:00
-- url     : https://prove2.me/theorems/a3d1db95-d6b3-53ae-a414-88f6f8675ffa
-- title:
--   Teich Frob: exists step
-- statement:
--   The Teich Frob construction uses the exists step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExistsWeightLeOfConvergesAt.lean#L204-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExistsWeightLeOfConvergesAt.lean#L204-L235

import Mathlib
import Definitions.hex_3b.hex_e0.Def_GroundTheory_PAdicHodge_ExtRobbaDMApprox
import Definitions.hex_b2.hex_c9.Def_GroundTheory_PAdicHodge_ExtRobbaUnits
import Definitions.hex_ec.hex_c7.Def_GroundTheory_PAdicHodge_ExtRobbaNewton
import Definitions.hex_01.hex_df.Def_GroundTheory_PAdicHodge_ExistsWeightLeOfConvergesAt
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
variable (F : T.TeichFrob)

theorem GroundTheory.PAdicHodge.TeichLift.TeichFrob.exists_step [IsAlgClosed L] (ha : 0 < F.a) (c : ℕ) {σ : Set.Ioo (0 : ℝ) 1}
    (z : T.RobbaExt σ) (r : Set.Ioc (0 : ℝ) σ) {ε : ℝ} (hε : 0 < ε) :
    ∃ t d R : T.B, T.ConvAll t ∧ T.ConvAll R ∧ ∃ hd : T.ConvAll d,
      F.toB t - algebraMap Γ T.B T.π ^ c * t = d - R ∧
      (∀ ρ : Set.Ioc (0 : ℝ) σ, (r : ℝ) ≤ ρ →
        T.extNorm σ ρ (z - T.ofAll d hd σ) ≤ ε ∧ gaussNorm (T.coeffB R) ρ ≤ ε) ∧
      (∀ ρ : ℝ, 0 < ρ → ρ < 1 → gaussNorm (T.coeffB t) ρ ≤
        max 2 (fwdConst (p ^ F.a) c ρ * ρ ^ (-(c : ℤ))) * gaussNorm (T.coeffB d) ρ) := by sorry

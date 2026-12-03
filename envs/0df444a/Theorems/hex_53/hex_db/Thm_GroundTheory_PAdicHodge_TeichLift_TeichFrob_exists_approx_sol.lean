-- Prove2me | Theorems.hex_53.hex_db.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_exists_approx_sol
-- name    : GroundTheory.PAdicHodge.TeichLift.TeichFrob.exists_approx_sol
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:47:52.473035+00:00
-- url     : https://prove2.me/theorems/53db1b94-c92b-427f-9549-7b02cd2977a6
-- title:
--   Teich Frob: exists approx sol
-- statement:
--   The Teich Frob construction uses the exists approx sol property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMApprox.lean#L90-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMApprox.lean#L90-L173

import Mathlib
import Definitions.hex_5c.hex_c4.Def_GroundTheory_PAdicHodge_ExtRobbaDMForward
import Definitions.hex_3b.hex_e0.Def_GroundTheory_PAdicHodge_ExtRobbaDMApprox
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
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
open GroundTheory.PAdicHodge.TeichLift.TeichFrob
variable (F : T.TeichFrob)

theorem GroundTheory.PAdicHodge.TeichLift.TeichFrob.exists_approx_sol [IsAlgClosed L] (ha : 0 < F.a) (c : ℕ) {d : T.B}
    (hd : ∀ ρ : ℝ, 0 < ρ → ρ < 1 → ConvergesAt (T.coeffB d) ρ) (K : ℕ) :
    ∃ t R : T.B, F.toB t - algebraMap Γ T.B T.π ^ c * t = d - R ∧
      (∀ ρ : ℝ, 0 < ρ → ρ < 1 → ConvergesAt (T.coeffB t) ρ ∧
        gaussNorm (T.coeffB t) ρ ≤
          max 2 (fwdConst (p ^ F.a) c ρ * ρ ^ (-(c : ℤ))) * gaussNorm (T.coeffB d) ρ) ∧
      (∀ ρ : ℝ, 0 < ρ → ρ < 1 → ConvergesAt (T.coeffB R) ρ ∧
        gaussNorm (T.coeffB R) ρ ≤
          ρ ^ (-((c * K : ℕ) : ℤ)) * (1 / 2 : ℝ) ^ ((p ^ F.a) ^ K - 1) *
            gaussNorm (T.coeffB d) ρ) := by sorry

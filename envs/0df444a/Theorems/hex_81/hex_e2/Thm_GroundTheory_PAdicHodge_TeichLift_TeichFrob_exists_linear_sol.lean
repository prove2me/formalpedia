-- Prove2me | Theorems.hex_81.hex_e2.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_exists_linear_sol
-- name    : GroundTheory.PAdicHodge.TeichLift.TeichFrob.exists_linear_sol
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:13:20.977463+00:00
-- url     : https://prove2.me/theorems/81e2ebdf-b927-49e3-bde3-fc43ffa57971
-- title:
--   Teich Frob: exists linear sol
-- statement:
--   The Teich Frob construction uses the exists linear sol property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMLinear.lean#L153-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMLinear.lean#L153-L179

import Mathlib
import Definitions.hex_ff.hex_13.Def_GroundTheory_PAdicHodge_ExtRobbaDMRankOne
import Definitions.hex_60.hex_9e.Def_GroundTheory_PAdicHodge_ExtRobbaDMLinear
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
variable {F : T.TeichFrob}
variable (F)

theorem GroundTheory.PAdicHodge.TeichLift.TeichFrob.exists_linear_sol [IsAlgClosed L] (ha : 0 < F.a) {α : Γ} (hα : α ∈ T.int)
    (hα1 : ‖T.red α‖ = 1) (γ y : Γ) :
    ∃ x : Γ, α * F.φ x - γ * x = y ∧ ∀ ρ Y : ℝ, 0 < ρ → ρ < 1 →
      ConvergesAt (T.zcoeff γ) ρ → ConvergesAt (T.zcoeff y) ρ → 0 ≤ Y →
      gaussNorm (T.zcoeff γ) ρ ≤ Y ^ (p ^ F.a - 1) → gaussNorm (T.zcoeff y) ρ ≤ Y ^ p ^ F.a →
      ∀ n : ℕ, ‖T.coeff x n‖ * ρ ^ n ≤ Y := by sorry

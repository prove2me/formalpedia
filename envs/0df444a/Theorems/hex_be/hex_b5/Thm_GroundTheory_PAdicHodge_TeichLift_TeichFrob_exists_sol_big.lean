-- Prove2me | Theorems.hex_be.hex_b5.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_exists_sol_big
-- name    : GroundTheory.PAdicHodge.TeichLift.TeichFrob.exists_sol_big
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:10:31.397317+00:00
-- url     : https://prove2.me/theorems/beb54c90-5659-52ab-b2a7-9d09b2759eff
-- title:
--   Teich Frob: exists sol big
-- statement:
--   The Teich Frob construction uses the exists sol big property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMSplit.lean#L173-L269
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMSplit.lean#L173-L269

import Mathlib
import Definitions.hex_60.hex_9e.Def_GroundTheory_PAdicHodge_ExtRobbaDMLinear
import Definitions.hex_d4.hex_86.Def_GroundTheory_PAdicHodge_ExtRobbaDMSplit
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
open Laurent Filter Topology
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
open GroundTheory.PAdicHodge.TeichLift.TeichFrob
variable (F : T.TeichFrob)

theorem GroundTheory.PAdicHodge.TeichLift.TeichFrob.exists_sol_big [IsAlgClosed L] (ha : 0 < F.a) (c : ℕ) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    {b : T.B} (hbig : ∀ n, T.coeffB b n = 0 ∨ θ ≤ ‖T.coeffB b n‖) :
    ∃ z : T.B, F.toB z - algebraMap Γ T.B T.π ^ c * z = b ∧ ∀ ρ : ℝ, 0 < ρ → ρ < 1 →
      ConvergesAt (T.coeffB b) ρ → ∀ n, ‖T.coeffB z n‖ * ρ ^ n ≤ θ⁻¹ * gaussNorm (T.coeffB b) ρ := by sorry

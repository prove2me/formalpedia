-- Prove2me | Theorems.hex_53.hex_58.Thm_GroundTheory_PAdicHodge_TeichLift_finSum_gaussNorm_le
-- name    : GroundTheory.PAdicHodge.TeichLift.finSum_gaussNorm_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:39:37.107259+00:00
-- url     : https://prove2.me/theorems/5358e360-f884-44b4-8c06-d49609fabeeb
-- title:
--   Teich Lift: fin Sum gauss Norm le
-- statement:
--   The Teich Lift construction uses the fin Sum gauss Norm le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMRankOne.lean#L86-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMRankOne.lean#L86-L91

import Mathlib
import Definitions.hex_5f.hex_9b.Def_GroundTheory_PAdicHodge_ExtRobbaFrob
import Definitions.hex_ff.hex_13.Def_GroundTheory_PAdicHodge_ExtRobbaDMRankOne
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
open Polynomial Laurent Filter Topology
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)

theorem GroundTheory.PAdicHodge.TeichLift.finSum_gaussNorm_le {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (a : ℕ → L) {Y : ℝ} (hY : 0 ≤ Y)
    (n : ℕ) (h : ∀ i < n, ‖a i‖ * ρ ^ i ≤ Y) :
    ConvergesAt (T.zcoeff (T.finSum a n)) ρ ∧ gaussNorm (T.zcoeff (T.finSum a n)) ρ ≤ Y := by sorry

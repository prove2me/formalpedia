-- Prove2me | Theorems.hex_5f.hex_75.Thm_GroundTheory_PAdicHodge_TeichLift_gaussNorm_neg_part_le
-- name    : GroundTheory.PAdicHodge.TeichLift.gaussNorm_neg_part_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:48:47.831396+00:00
-- url     : https://prove2.me/theorems/5f75dbb4-1a61-58dd-950a-12d1b3a28d32
-- title:
--   Teich Lift: gauss Norm neg part le
-- statement:
--   The Teich Lift construction uses the gauss Norm neg part le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaUnits.lean#L113-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaUnits.lean#L113-L125

import Mathlib
import Definitions.hex_ee.hex_3d.Def_GroundTheory_PAdicHodge_ExtRobbaUnion
import Definitions.hex_b2.hex_c9.Def_GroundTheory_PAdicHodge_ExtRobbaUnits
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
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
variable {ρ1 : Set.Ioo (0 : ℝ) 1}

theorem GroundTheory.PAdicHodge.TeichLift.gaussNorm_neg_part_le {c : T.B} {σ ρ C' : ℝ} (hσ : 0 < σ) (hσρ : σ ≤ ρ) (hC : 0 ≤ C')
    (hc0 : ∀ k : ℤ, 0 ≤ k → T.coeffB c k = 0) (hcw : ∀ k : ℤ, ‖T.coeffB c k‖ * σ ^ k ≤ C') :
    gaussNorm (T.coeffB c) ρ ≤ C' * (σ / ρ) := by sorry

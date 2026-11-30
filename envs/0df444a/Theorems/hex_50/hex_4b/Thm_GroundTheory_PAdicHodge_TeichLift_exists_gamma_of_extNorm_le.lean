-- Prove2me | Theorems.hex_50.hex_4b.Thm_GroundTheory_PAdicHodge_TeichLift_exists_gamma_of_extNorm_le
-- name    : GroundTheory.PAdicHodge.TeichLift.exists_gamma_of_extNorm_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:48:26.355775+00:00
-- url     : https://prove2.me/theorems/504bb226-e68b-5afe-ae3b-8df34c46dc6b
-- title:
--   Teich Lift: exists gamma of ext Norm le
-- statement:
--   The Teich Lift construction uses the exists gamma of ext Norm le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeDescentBounded.lean#L63-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeDescentBounded.lean#L63-L207

import Mathlib
import Definitions.hex_ac.hex_9c.Def_GroundTheory_PAdicHodge_ExtRobbaEigenGlue
import Definitions.hex_4c.hex_ee.Def_GroundTheory_PAdicHodge_ExtRobbaLimit
import Definitions.hex_98.hex_fc.Def_GroundTheory_PAdicHodge_SlopeDescentBounded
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
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
variable {T}

theorem GroundTheory.PAdicHodge.TeichLift.exists_gamma_of_extNorm_le [CompleteSpace L] {σ : Set.Ioo (0 : ℝ) 1} (x : T.RobbaExt σ) {C β : ℝ} (b : ℕ)
    (hb : β - 1 < b) (hx : ∀ s : Set.Ioc (0 : ℝ) σ, T.extNorm σ s x ≤ C * (s : ℝ) ^ (-β)) :
    ∃ w : Γ, ∃ hw : algebraMap Γ T.B w ∈ T.Econ σ,
      T.ofAll _ (convAll_π_pow b) σ * x = ((⟨algebraMap Γ T.B w, hw⟩ : T.Econ σ) : T.RobbaExt σ) := by sorry

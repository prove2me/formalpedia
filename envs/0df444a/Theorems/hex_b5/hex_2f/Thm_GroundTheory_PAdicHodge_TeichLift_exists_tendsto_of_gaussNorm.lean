-- Prove2me | Theorems.hex_b5.hex_2f.Thm_GroundTheory_PAdicHodge_TeichLift_exists_tendsto_of_gaussNorm
-- name    : GroundTheory.PAdicHodge.TeichLift.exists_tendsto_of_gaussNorm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T18:47:22.629135+00:00
-- url     : https://prove2.me/theorems/b52f8e1c-f536-52d9-99d3-fda7c57826ee
-- title:
--   Teich Lift: exists tendsto of gauss Norm
-- statement:
--   The Teich Lift construction uses the exists tendsto of gauss Norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExistsWeightLeOfConvergesAt.lean#L182-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExistsWeightLeOfConvergesAt.lean#L182-L198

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

theorem GroundTheory.PAdicHodge.TeichLift.exists_tendsto_of_gaussNorm {σ : Set.Ioo (0 : ℝ) 1} (s : ℕ → T.Econ σ)
    (h : ∀ ρ : Set.Ioc (0 : ℝ) σ, ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      gaussNorm (T.coeffB ((s m : T.B) - s n)) ρ < ε) :
    ∃ l : T.RobbaExt σ, Tendsto (fun n => (s n : T.RobbaExt σ)) atTop (𝓝 l) := by sorry

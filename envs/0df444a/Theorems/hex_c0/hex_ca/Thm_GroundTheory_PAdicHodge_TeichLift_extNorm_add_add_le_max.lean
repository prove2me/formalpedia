-- Prove2me | Theorems.hex_c0.hex_ca.Thm_GroundTheory_PAdicHodge_TeichLift_extNorm_add_add_le_max
-- name    : GroundTheory.PAdicHodge.TeichLift.extNorm_add_add_le_max
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T18:57:11.000908+00:00
-- url     : https://prove2.me/theorems/c0ca7669-d6db-4d25-bcde-4bc4b19c1407
-- title:
--   Teich Lift: ext Norm add add le max
-- statement:
--   The Teich Lift construction uses the ext Norm add add le max property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaEigenGlue.lean#L105-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaEigenGlue.lean#L105-L108

import Mathlib
import Definitions.hex_01.hex_df.Def_GroundTheory_PAdicHodge_ExistsWeightLeOfConvergesAt
import Definitions.hex_d4.hex_86.Def_GroundTheory_PAdicHodge_ExtRobbaDMSplit
import Definitions.hex_ac.hex_9c.Def_GroundTheory_PAdicHodge_ExtRobbaEigenGlue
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

theorem GroundTheory.PAdicHodge.TeichLift.extNorm_add_add_le_max {σ : Set.Ioo (0 : ℝ) 1} (ρ : Set.Ioc (0 : ℝ) σ) (a b c : T.RobbaExt σ) :
    T.extNorm σ ρ (a + b + c) ≤ max (T.extNorm σ ρ a) (max (T.extNorm σ ρ b) (T.extNorm σ ρ c)) := by sorry

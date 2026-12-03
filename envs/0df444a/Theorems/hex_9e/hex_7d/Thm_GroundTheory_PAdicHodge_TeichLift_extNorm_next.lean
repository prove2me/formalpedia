-- Prove2me | Theorems.hex_9e.hex_7d.Thm_GroundTheory_PAdicHodge_TeichLift_extNorm_next
-- name    : GroundTheory.PAdicHodge.TeichLift.extNorm_next
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T05:32:22.441547+00:00
-- url     : https://prove2.me/theorems/9e7da130-3728-5ecd-a986-5dc4dbabf4f0
-- title:
--   Teich Lift: ext Norm next
-- statement:
--   The Teich Lift construction uses the ext Norm next property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaRoot.lean#L276-L281
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaRoot.lean#L276-L281

import Mathlib
import Definitions.hex_3e.hex_58.Def_GroundTheory_PAdicHodge_ExistsIsRootForallNormPowMulLe
import Definitions.hex_0f.hex_ff.Def_GroundTheory_PAdicHodge_ExtRobbaPointDiv
import Definitions.hex_b2.hex_c9.Def_GroundTheory_PAdicHodge_ExtRobbaUnits
import Definitions.hex_0e.hex_c2.Def_GroundTheory_PAdicHodge_ExtRobbaRoot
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
variable {ξ : T.int} (hξ : T.IsPrimOne ξ)
variable {ρ0 : Set.Ioo (0 : ℝ) 1}
variable (hr : T.ptRad ξ ≤ ρ0)
variable {hξ hr}

theorem GroundTheory.PAdicHodge.TeichLift.extNorm_next (y : T.RobbaExt ρ0) (σ : Set.Ioc (0 : ℝ) ρ0) :
    T.extNorm ρ0 σ (y - T.liftExt ρ0 (T.divStep hξ hr y).z (T.divStep hξ hr y).hV) =
      max (T.ptRad ξ) σ * T.extNorm ρ0 σ (T.divStep hξ hr y).next := by sorry

-- Prove2me | Theorems.hex_a2.hex_62.Thm_GroundTheory_PAdicHodge_TeichLift_extNorm_liftExt
-- name    : GroundTheory.PAdicHodge.TeichLift.extNorm_liftExt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T05:32:23.859892+00:00
-- url     : https://prove2.me/theorems/a262797e-6080-5113-a0c2-a6fa02422601
-- title:
--   Teich Lift: ext Norm lift Ext
-- statement:
--   The Teich Lift construction uses the ext Norm lift Ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaRoot.lean#L30-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaRoot.lean#L30-L38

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

theorem GroundTheory.PAdicHodge.TeichLift.extNorm_liftExt {ρ0 : Set.Ioo (0 : ℝ) 1} (z : L) {V : Γ} (hV : V ∈ T.int)
    (h1 : ‖T.red V‖ = 1) (σ : Set.Ioc (0 : ℝ) ρ0) :
    T.extNorm ρ0 σ (T.liftExt ρ0 z hV) = ‖z‖ := by sorry

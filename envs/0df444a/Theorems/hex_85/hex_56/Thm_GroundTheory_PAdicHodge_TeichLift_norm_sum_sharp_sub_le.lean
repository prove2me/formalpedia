-- Prove2me | Theorems.hex_85.hex_56.Thm_GroundTheory_PAdicHodge_TeichLift_norm_sum_sharp_sub_le
-- name    : GroundTheory.PAdicHodge.TeichLift.norm_sum_sharp_sub_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T05:32:18.88745+00:00
-- url     : https://prove2.me/theorems/85569a66-c4b1-58a9-9825-5dc4517c754b
-- title:
--   Teich Lift: norm sum sharp sub le
-- statement:
--   The Teich Lift construction uses the norm sum sharp sub le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaRoot.lean#L162-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaRoot.lean#L162-L183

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

theorem GroundTheory.PAdicHodge.TeichLift.norm_sum_sharp_sub_le {ι : Type*} (s : Finset ι) (a : ι → L) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ i ∈ s, ‖a i‖ ≤ M) :
    ‖∑ i ∈ s, T.ptSharp hξ (a i) - T.ptSharp hξ (∑ i ∈ s, a i)‖ ≤ T.ptRad ξ * M := by sorry

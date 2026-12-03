-- Prove2me | Theorems.hex_c2.hex_3e.Thm_GroundTheory_PAdicHodge_TeichLift_ptEval_coe_algebraMap
-- name    : GroundTheory.PAdicHodge.TeichLift.ptEval_coe_algebraMap
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T05:32:15.24522+00:00
-- url     : https://prove2.me/theorems/c23e31aa-15a6-5582-a509-1c2c2c2be856
-- title:
--   Teich Lift: pt Eval coe algebra Map
-- statement:
--   The Teich Lift construction uses the pt Eval coe algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaRoot.lean#L467-L471
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaRoot.lean#L467-L471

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

theorem GroundTheory.PAdicHodge.TeichLift.ptEval_coe_algebraMap {η : T.int} (hη : T.IsPrimOne η) {ρ0 : Set.Ioo (0 : ℝ) 1}
    (hr : T.ptRad η ≤ ρ0) {X : Γ} (hX : algebraMap Γ T.B X ∈ T.Econ ρ0) :
    T.ptEval hη hr ((⟨algebraMap Γ T.B X, hX⟩ : T.Econ ρ0) : T.RobbaExt ρ0) = T.ptE hη X := by sorry

-- Prove2me | Theorems.hex_51.hex_26.Thm_GroundTheory_PAdicHodge_TeichLift_IsUnitTerm_gaussNorm_mul_teich
-- name    : GroundTheory.PAdicHodge.TeichLift.IsUnitTerm.gaussNorm_mul_teich
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:49:07.324208+00:00
-- url     : https://prove2.me/theorems/512606c8-9f95-5e3b-892e-0b98817279b9
-- title:
--   Is Unit Term: gauss Norm mul teich
-- statement:
--   The Is Unit Term construction uses the gauss Norm mul teich property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaFixedTerm.lean#L170-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaFixedTerm.lean#L170-L181

import Mathlib
import Definitions.hex_f9.hex_18.Def_GroundTheory_PAdicHodge_DMTeichBasic
import Definitions.hex_4a.hex_c4.Def_GroundTheory_PAdicHodge_DMTeichPow
import Definitions.hex_41.hex_0a.Def_GroundTheory_PAdicHodge_ExtRobbaFixedTerm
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
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
variable {T}

theorem GroundTheory.PAdicHodge.TeichLift.IsUnitTerm.gaussNorm_mul_teich {P : T.B} {i : ℤ} (h : T.IsUnitTerm P i) (a : L) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) :
    gaussNorm (T.coeffB (P * algebraMap Γ T.B (T.teich a))) r = r ^ i * ‖a‖ := by sorry

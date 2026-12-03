-- Prove2me | Theorems.hex_cf.hex_c0.Thm_GroundTheory_PAdicHodge_TeichLift_tay_succ
-- name    : GroundTheory.PAdicHodge.TeichLift.tay_succ
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T05:32:15.674324+00:00
-- url     : https://prove2.me/theorems/cfc0064e-3f43-5b92-a876-bd827b2737c8
-- title:
--   Teich Lift: tay succ
-- statement:
--   The Teich Lift construction uses the tay succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaRoot.lean#L252-L253
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaRoot.lean#L252-L253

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

theorem GroundTheory.PAdicHodge.TeichLift.tay_succ (x : T.RobbaExt ρ0) (j : ℕ) :
    T.tay hξ hr x (j + 1) = (T.divStep hξ hr (T.tay hξ hr x j)).next := by sorry

-- Prove2me | Theorems.hex_7b.hex_0d.Thm_GroundTheory_PAdicHodge_TeichLift_gaussNorm_prim
-- name    : GroundTheory.PAdicHodge.TeichLift.gaussNorm_prim
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:49:30.492287+00:00
-- url     : https://prove2.me/theorems/7b0dc106-184f-5fd1-ae91-d3001b0587d6
-- title:
--   Teich Lift: gauss Norm prim
-- statement:
--   The Teich Lift construction uses the gauss Norm prim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExistsIsRootForallNormPowMulLe.lean#L135-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExistsIsRootForallNormPowMulLe.lean#L135-L156

import Mathlib
import Definitions.hex_d7.hex_e6.Def_GroundTheory_PAdicHodge_ExtRobbaRootPoly
import Definitions.hex_62.hex_bb.Def_GroundTheory_PAdicHodge_ExtRobbaUntilt
import Definitions.hex_ec.hex_c7.Def_GroundTheory_PAdicHodge_ExtRobbaNewton
import Definitions.hex_3e.hex_58.Def_GroundTheory_PAdicHodge_ExistsIsRootForallNormPowMulLe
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
open Polynomial
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
  {ρ0 : Set.Ioo (0 : ℝ) 1}
variable {ξ : T.int} (hξ : T.IsPrimOne ξ)
include hξ

theorem GroundTheory.PAdicHodge.TeichLift.gaussNorm_prim {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    gaussNorm (T.zcoeff (ξ : Γ)) ρ = max ‖T.coeff (ξ : Γ) 0‖ ρ := by sorry

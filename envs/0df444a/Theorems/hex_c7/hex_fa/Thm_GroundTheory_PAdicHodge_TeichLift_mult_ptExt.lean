-- Prove2me | Theorems.hex_c7.hex_fa.Thm_GroundTheory_PAdicHodge_TeichLift_mult_ptExt
-- name    : GroundTheory.PAdicHodge.TeichLift.mult_ptExt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:48:50.637233+00:00
-- url     : https://prove2.me/theorems/c7fa3c31-d83a-5dce-950b-779e70c5bcf3
-- title:
--   Teich Lift: mult pt Ext
-- statement:
--   The Teich Lift construction uses the mult pt Ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/IsUnitOfRadOfMultEqZero.lean#L159-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/IsUnitOfRadOfMultEqZero.lean#L159-L166

import Mathlib
import Definitions.hex_3e.hex_58.Def_GroundTheory_PAdicHodge_ExistsIsRootForallNormPowMulLe
import Definitions.hex_0f.hex_ff.Def_GroundTheory_PAdicHodge_ExtRobbaPointDiv
import Definitions.hex_b2.hex_c9.Def_GroundTheory_PAdicHodge_ExtRobbaUnits
import Definitions.hex_f6.hex_91.Def_GroundTheory_PAdicHodge_IsUnitOfRadOfMultEqZero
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
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
variable {ξ : T.int} (hξ : T.IsPrimOne ξ)
variable {ρ0 : Set.Ioo (0 : ℝ) 1}
include hξ

theorem GroundTheory.PAdicHodge.TeichLift.mult_ptExt {σ : ℝ} (hσ : 0 < σ ∧ σ < ρ0) :
    T.mult (T.ξExt ξ ρ0) σ = if σ = T.ptRad ξ then 1 else 0 := by sorry

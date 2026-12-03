-- Prove2me | Theorems.hex_81.hex_dc.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_mult__Ext_ec664a751efd
-- name    : P2M_GroundTheory_PAdicHodge_TeichLift_mult__Ext_ec664a751efd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T05:32:24.53615+00:00
-- url     : https://prove2.me/theorems/81dccc6e-84b4-54db-a656-3379089b1d43
-- title:
--   P2 M Ground Theory PAdic Hodge Teich Lift mult  Ext ec664a751efd: P2 M Ground Theory PAdic Hodge Teich Lift mult  Ext ec664a751efd
-- statement:
--   The P2 M Ground Theory PAdic Hodge Teich Lift mult  Ext ec664a751efd construction uses the P2 M Ground Theory PAdic Hodge Teich Lift mult  Ext ec664a751efd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaRoot.lean#L206-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaRoot.lean#L206-L208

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
include hξ

theorem P2M_GroundTheory_PAdicHodge_TeichLift_mult__Ext_ec664a751efd {ρ0 : Set.Ioo (0 : ℝ) 1} (hr : T.ptRad ξ < ρ0) :
    T.mult (T.ξExt ξ ρ0) (T.ptRad ξ) = 1 := by sorry

alias «GroundTheory».«PAdicHodge».«TeichLift».«mult_ξExt» := P2M_GroundTheory_PAdicHodge_TeichLift_mult__Ext_ec664a751efd

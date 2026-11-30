-- Prove2me | Theorems.hex_7f.hex_d3.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_ptRad_le_extNorm__Ext_b405096507fd
-- name    : P2M_GroundTheory_PAdicHodge_TeichLift_ptRad_le_extNorm__Ext_b405096507fd
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T23:52:28.474157+00:00
-- url     : https://prove2.me/theorems/7fd355aa-a632-45f7-8497-d97bbb7206b9
-- title:
--   P2 M Ground Theory PAdic Hodge Teich Lift pt Rad le ext Norm  Ext b405096507fd: P2 M Ground Theory PAdic Hodge Teich Lift pt Rad le ext Norm  Ext b405096507fd
-- statement:
--   The P2 M Ground Theory PAdic Hodge Teich Lift pt Rad le ext Norm  Ext b405096507fd construction uses the P2 M Ground Theory PAdic Hodge Teich Lift pt Rad le ext Norm  Ext b405096507fd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaPointDiv.lean#L172-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaPointDiv.lean#L172-L180

import Mathlib
import Definitions.hex_68.hex_b4.Def_GroundTheory_PAdicHodge_ExtRobbaPointEval
import Definitions.hex_0f.hex_ff.Def_GroundTheory_PAdicHodge_ExtRobbaPointDiv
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
  {ξ : T.int} (hξ : T.IsPrimOne ξ)
variable {ρ0 : Set.Ioo (0 : ℝ) 1}

theorem P2M_GroundTheory_PAdicHodge_TeichLift_ptRad_le_extNorm__Ext_b405096507fd (ρ : Set.Ioc (0 : ℝ) ρ0) :
    T.ptRad ξ ≤ T.extNorm ρ0 ρ (T.ξExt ξ ρ0) := by sorry

alias «GroundTheory».«PAdicHodge».«TeichLift».«ptRad_le_extNorm_ξExt» := P2M_GroundTheory_PAdicHodge_TeichLift_ptRad_le_extNorm__Ext_b405096507fd

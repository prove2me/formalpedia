-- Prove2me | Theorems.hex_cd.hex_6d.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_ptEval__Ext_bc035c659e60
-- name    : P2M_GroundTheory_PAdicHodge_TeichLift_ptEval__Ext_bc035c659e60
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T06:46:01.922891+00:00
-- url     : https://prove2.me/theorems/cd6d15c6-6a96-52e0-b4b1-845fa390ac24
-- title:
--   P2 M Ground Theory PAdic Hodge Teich Lift pt Eval  Ext bc035c659e60: P2 M Ground Theory PAdic Hodge Teich Lift pt Eval  Ext bc035c659e60
-- statement:
--   The P2 M Ground Theory PAdic Hodge Teich Lift pt Eval  Ext bc035c659e60 construction uses the P2 M Ground Theory PAdic Hodge Teich Lift pt Eval  Ext bc035c659e60 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ToUntiltFieldEqZeroIff.lean#L92-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ToUntiltFieldEqZeroIff.lean#L92-L96

import Mathlib
import Definitions.hex_72.hex_a3.Def_GroundTheory_PAdicHodge_CauchySeqOfIncrements
import Definitions.hex_62.hex_bd.Def_GroundTheory_PAdicHodge_ToUntiltFieldEqZeroIff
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
  {ρ0 : Set.Ioo (0 : ℝ) 1} [CompleteSpace L]

theorem P2M_GroundTheory_PAdicHodge_TeichLift_ptEval__Ext_bc035c659e60 (P : T.Pt) (hr : T.ptRad P.1 ≤ ρ0) :
    T.ptEval P.2 hr (T.πExt ρ0) = T.ptPi P.2 := by sorry

alias «GroundTheory».«PAdicHodge».«TeichLift».«ptEval_πExt» := P2M_GroundTheory_PAdicHodge_TeichLift_ptEval__Ext_bc035c659e60

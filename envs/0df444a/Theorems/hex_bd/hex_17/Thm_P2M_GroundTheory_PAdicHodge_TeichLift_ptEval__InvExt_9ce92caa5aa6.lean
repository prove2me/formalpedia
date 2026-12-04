-- Prove2me | Theorems.hex_bd.hex_17.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_ptEval__InvExt_9ce92caa5aa6
-- name    : P2M_GroundTheory_PAdicHodge_TeichLift_ptEval__InvExt_9ce92caa5aa6
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T06:46:03.05809+00:00
-- url     : https://prove2.me/theorems/bd172af7-f399-5389-9b52-5f8316ba65cc
-- title:
--   P2 M Ground Theory PAdic Hodge Teich Lift pt Eval  Inv Ext 9ce92caa5aa6: P2 M Ground Theory PAdic Hodge Teich Lift pt Eval  Inv Ext 9ce92caa5aa6
-- statement:
--   The P2 M Ground Theory PAdic Hodge Teich Lift pt Eval  Inv Ext 9ce92caa5aa6 construction uses the P2 M Ground Theory PAdic Hodge Teich Lift pt Eval  Inv Ext 9ce92caa5aa6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ToUntiltFieldEqZeroIff.lean#L98-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ToUntiltFieldEqZeroIff.lean#L98-L102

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

theorem P2M_GroundTheory_PAdicHodge_TeichLift_ptEval__InvExt_9ce92caa5aa6 (P : T.Pt) (hr : T.ptRad P.1 ≤ ρ0) :
    T.ptEval P.2 hr (T.πInvExt ρ0) = (T.ptPi P.2)⁻¹ := by sorry

alias «GroundTheory».«PAdicHodge».«TeichLift».«ptEval_πInvExt» := P2M_GroundTheory_PAdicHodge_TeichLift_ptEval__InvExt_9ce92caa5aa6

-- Prove2me | Theorems.hex_94.hex_28.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_ptEval__Ext_eq_ptE_67d2c007f064
-- name    : P2M_GroundTheory_PAdicHodge_TeichLift_ptEval__Ext_eq_ptE_67d2c007f064
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-19T00:08:15.400602+00:00
-- url     : https://prove2.me/theorems/942857d8-3cf9-5ba1-8a92-cd8504779e43
-- title:
--   P2 M Ground Theory PAdic Hodge Teich Lift pt Eval  Ext eq pt E 67d2c007f064: P2 M Ground Theory PAdic Hodge Teich Lift pt Eval  Ext eq pt E 67d2c007f064
-- statement:
--   The P2 M Ground Theory PAdic Hodge Teich Lift pt Eval  Ext eq pt E 67d2c007f064 construction uses the P2 M Ground Theory PAdic Hodge Teich Lift pt Eval  Ext eq pt E 67d2c007f064 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/PtEvalPtProdEqZeroOfMem.lean#L247-L249
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/PtEvalPtProdEqZeroOfMem.lean#L247-L249

import Mathlib
import Definitions.hex_a9.hex_d7.Def_GroundTheory_PAdicHodge_IsUnitAnnResOfMultEqZero
import Definitions.hex_32.hex_a4.Def_GroundTheory_PAdicHodge_ExtRobbaBezout
import Definitions.hex_49.hex_4a.Def_GroundTheory_PAdicHodge_PtEvalPtProdEqZeroOfMem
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
  {ρ0 : Set.Ioo (0 : ℝ) 1} {σ0 : Set.Ioc (0 : ℝ) ρ0} [CompleteSpace L] [IsAlgClosed L]

theorem P2M_GroundTheory_PAdicHodge_TeichLift_ptEval__Ext_eq_ptE_67d2c007f064 (P : T.Pt) (hr : T.ptRad P.1 ≤ ρ0) (Q : T.int) :
    T.ptEval P.2 hr (T.ξExt Q ρ0) = T.ptE P.2 (Q : Γ) := by sorry

alias «GroundTheory».«PAdicHodge».«TeichLift».«ptEval_ξExt_eq_ptE» := P2M_GroundTheory_PAdicHodge_TeichLift_ptEval__Ext_eq_ptE_67d2c007f064

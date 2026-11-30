-- Prove2me | Theorems.hex_55.hex_aa.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_res__Ext_e15b57d27c97
-- name    : P2M_GroundTheory_PAdicHodge_TeichLift_res__Ext_e15b57d27c97
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:34:42.291499+00:00
-- url     : https://prove2.me/theorems/55aaa5df-1493-54ed-8db2-393e628e70c4
-- title:
--   P2 M Ground Theory PAdic Hodge Teich Lift res  Ext e15b57d27c97: P2 M Ground Theory PAdic Hodge Teich Lift res  Ext e15b57d27c97
-- statement:
--   The P2 M Ground Theory PAdic Hodge Teich Lift res  Ext e15b57d27c97 construction uses the P2 M Ground Theory PAdic Hodge Teich Lift res  Ext e15b57d27c97 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/IsUnitOfRadOfMultEqZero.lean#L62-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/IsUnitOfRadOfMultEqZero.lean#L62-L64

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

theorem P2M_GroundTheory_PAdicHodge_TeichLift_res__Ext_e15b57d27c97 {ρ0 ρ1 : Set.Ioo (0 : ℝ) 1} (h : (ρ1 : ℝ) ≤ ρ0) :
    T.res h (T.ξExt ξ ρ0) = T.ξExt ξ ρ1 := by sorry

alias «GroundTheory».«PAdicHodge».«TeichLift».«res_ξExt» := P2M_GroundTheory_PAdicHodge_TeichLift_res__Ext_e15b57d27c97

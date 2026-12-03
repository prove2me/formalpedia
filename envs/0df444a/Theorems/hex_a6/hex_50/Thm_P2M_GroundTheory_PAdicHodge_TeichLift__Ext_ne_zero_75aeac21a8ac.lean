-- Prove2me | Theorems.hex_a6.hex_50.Thm_P2M_GroundTheory_PAdicHodge_TeichLift__Ext_ne_zero_75aeac21a8ac
-- name    : P2M_GroundTheory_PAdicHodge_TeichLift__Ext_ne_zero_75aeac21a8ac
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T05:32:23.263402+00:00
-- url     : https://prove2.me/theorems/a650902c-1e78-54cd-942b-e5ecf05d69d9
-- title:
--   P2 M Ground Theory PAdic Hodge Teich Lift  Ext ne zero 75aeac21a8ac: P2 M Ground Theory PAdic Hodge Teich Lift  Ext ne zero 75aeac21a8ac
-- statement:
--   The P2 M Ground Theory PAdic Hodge Teich Lift  Ext ne zero 75aeac21a8ac construction uses the P2 M Ground Theory PAdic Hodge Teich Lift  Ext ne zero 75aeac21a8ac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaRoot.lean#L186-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaRoot.lean#L186-L190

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

theorem P2M_GroundTheory_PAdicHodge_TeichLift__Ext_ne_zero_75aeac21a8ac {ρ0 : Set.Ioo (0 : ℝ) 1} : T.ξExt ξ ρ0 ≠ 0 := by sorry

alias «GroundTheory».«PAdicHodge».«TeichLift».«ξExt_ne_zero» := P2M_GroundTheory_PAdicHodge_TeichLift__Ext_ne_zero_75aeac21a8ac

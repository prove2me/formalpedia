-- Prove2me | Theorems.hex_9a.hex_74.Thm_GroundTheory_PAdicHodge_PhiModule_UnitOrd_ord_unit_mul
-- name    : GroundTheory.PAdicHodge.PhiModule.UnitOrd.ord_unit_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:13:10.048367+00:00
-- url     : https://prove2.me/theorems/9a7402a1-03c1-4e28-bc3c-c96185a2e985
-- title:
--   Unit Ord: ord unit mul
-- statement:
--   The Unit Ord construction uses the ord unit mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopePhiModule.lean#L143-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopePhiModule.lean#L143-L145

import Mathlib
import Definitions.hex_d4.hex_80.Def_GroundTheory_PAdicHodge_SlopePhiModule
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
open GroundTheory.PAdicHodge.PhiModule
open Matrix Module
set_option linter.unusedSectionVars false
variable {R : Type*} [CommRing R] {φ : R →+* R}
variable {M : Type*} [AddCommGroup M] [Module R M]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
open GroundTheory.PAdicHodge.PhiModule.UnitOrd
variable (v : UnitOrd R φ)

theorem GroundTheory.PAdicHodge.PhiModule.UnitOrd.ord_unit_mul {x y : R} (hx : IsUnit x) (hy : IsUnit y) :
    v.ord (hx.mul hy).unit = v.ord hx.unit + v.ord hy.unit := by sorry

-- Prove2me | Theorems.hex_70.hex_12.Thm_Nikodym_LowerBound_PrivateFamily_add_smul_notMem_anchors
-- name    : Nikodym.LowerBound.PrivateFamily.add_smul_notMem_anchors
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:37:08.54747+00:00
-- url     : https://prove2.me/theorems/70124d85-005e-58ed-9561-99c255e3f589
-- title:
--   Private Family: add smul not Mem anchors
-- statement:
--   Blueprint C04: the points `b e + a • v e` with `a ≠ 0` of the `e`-th line are not anchors of
--   the family.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/InterpolationCut.lean#L49-L55
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/InterpolationCut.lean#L49-L55

import Definitions.hex_ec.hex_a5.Def_Nikodym_LowerBound_Grid_OmittedConditions
import Definitions.hex_b0.hex_0b.Def_Nikodym_LowerBound_Hilbert_Gap
import Definitions.hex_84.hex_7a.Def_Nikodym_LowerBound_Lines_Vanishing
import Definitions.hex_25.hex_27.Def_Nikodym_LowerBound_PrivateFamily
import Definitions.hex_47.hex_93.Def_Nikodym_LowerBound_InterpolationCut
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset
variable {K : Type*} [Field K] {d : ℕ} {F : Type*} [Field F] [Fintype F] [Algebra F K]
variable {E : Type*} [Fintype E]
open Nikodym.LowerBound.PrivateFamily
omit [Fintype F] [Algebra F K]

theorem Nikodym.LowerBound.PrivateFamily.add_smul_notMem_anchors (P : PrivateFamily F d E) (e : E) {a : F} (ha : a ≠ 0) :
    P.b e + a • P.v e ∉ P.anchors := by sorry

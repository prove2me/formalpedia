-- Prove2me | Theorems.hex_bb.hex_41.Thm_Auto_det3_add_left
-- name    : Auto.det3_add_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:44:38.818141+00:00
-- url     : https://prove2.me/theorems/bb417001-d057-5800-8e36-8429018ac074
-- title:
--   Auto: det3 add left
-- statement:
--   The Auto construction uses the det3 add left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L48-L51
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L48-L51

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ
set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open EuclideanSpace

theorem Auto.det3_add_left (u u' v w : EuclideanSpace ℝ (Fin 3)) :
    det3 (u + u') v w = det3 u v w + det3 u' v w := by sorry

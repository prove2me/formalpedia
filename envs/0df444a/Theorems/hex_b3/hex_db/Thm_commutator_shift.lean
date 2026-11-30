-- Prove2me | Theorems.hex_b3.hex_db.Thm_commutator_shift
-- name    : commutator_shift
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T15:43:20.816129+00:00
-- url     : https://prove2.me/theorems/b3dbe26b-ed7e-5f90-8b79-bf68a7876c6e
-- title:
--   commutator shift: commutator shift
-- statement:
--   `[S*, S] = P₀`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L146-L154
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L146-L154

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ENNReal

theorem commutator_shift : shiftAdj * shift - shift * shiftAdj = projE0 := by sorry

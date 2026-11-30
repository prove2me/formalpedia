-- Prove2me | Theorems.hex_6d.hex_8c.Thm_Nikodym_MultiQuad_repr_eq_of_sum_eq
-- name    : Nikodym.MultiQuad.repr_eq_of_sum_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:02:15.619129+00:00
-- url     : https://prove2.me/theorems/6d8caae3-90f5-5db1-8d52-9d430c627977
-- title:
--   Multi Quad: repr eq of sum eq
-- statement:
--   Blueprint K03: uniqueness of coordinates.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Basis.lean#L80-L86
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Basis.lean#L80-L86

import Definitions.hex_59.hex_f7.Def_Nikodym_MultiQuadratic_Order
import Definitions.hex_8a.hex_fd.Def_Nikodym_MultiQuadratic_Kummer
import Definitions.hex_5b.hex_19.Def_Nikodym_MultiQuadratic_Basis
import Theorems.hex_30.hex_1e.Thm_Nikodym_MultiQuad_Admissible_mono

set_option autoImplicit true
open Finset
open scoped symmDiff
open Nikodym Nikodym.MultiQuad
noncomputable section
variable {m : ℕ} {r : Fin m → ℕ}

theorem Nikodym.MultiQuad.repr_eq_of_sum_eq (hr1 : ∀ j, 1 < r j) (hsq : ∀ j, Squarefree (r j))
    (hcop : ∀ j k, j ≠ k → Nat.Coprime (r j) (r k)) {x : Order r} {c : Finset (Fin m) → ℤ}
    (hx : x = ∑ S, (c S : Order r) * mono r S) (S : Finset (Fin m)) :
    (monoBasis hr1 hsq hcop).repr x S = c S := by sorry

-- Prove2me | Theorems.hex_95.hex_93.Thm_Nikodym_MultiQuad_emb_conj
-- name    : Nikodym.MultiQuad.emb_conj
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:12:52.445825+00:00
-- url     : https://prove2.me/theorems/9593fe43-6025-4a8e-a9de-869ad9fe3b1f
-- title:
--   Multi Quad: emb conj
-- statement:
--   Blueprint K02: pointwise form of `emb_comp_conj`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Order.lean#L274-L276
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Order.lean#L274-L276

import Mathlib
import Definitions.hex_59.hex_f7.Def_Nikodym_MultiQuadratic_Order
set_option autoImplicit true
open MvPolynomial Finset
open scoped symmDiff
open Nikodym Nikodym.MultiQuad
noncomputable section
variable {m : ℕ}

theorem Nikodym.MultiQuad.emb_conj (r : Fin m → ℕ) (ε : Fin m → ℤˣ) (x : Order r) :
    emb r ε x = emb r 1 (conj r ε x) := by sorry

-- Prove2me | Theorems.hex_d5.hex_19.Thm_Nikodym_MultiQuad_exists_int_sum_emb
-- name    : Nikodym.MultiQuad.exists_int_sum_emb
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:15:56.200983+00:00
-- url     : https://prove2.me/theorems/d5190c6a-95a3-5020-8957-598112029aa9
-- title:
--   Multi Quad: exists int sum emb
-- statement:
--   Blueprint K04: the trace `∑ ε, σ_ε(x)` is an integer (the `trace_int` field of the
--   scaffold).
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Basis.lean#L243-L249
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Basis.lean#L243-L249

import Definitions.hex_59.hex_f7.Def_Nikodym_MultiQuadratic_Order
import Definitions.hex_8a.hex_fd.Def_Nikodym_MultiQuadratic_Kummer
import Definitions.hex_5b.hex_19.Def_Nikodym_MultiQuadratic_Basis
set_option autoImplicit true
open Finset
open scoped symmDiff
open Nikodym Nikodym.MultiQuad
noncomputable section
variable {m : ℕ} {r : Fin m → ℕ}

theorem Nikodym.MultiQuad.exists_int_sum_emb (hr1 : ∀ j, 1 < r j) (hsq : ∀ j, Squarefree (r j))
    (hcop : ∀ j k, j ≠ k → Nat.Coprime (r j) (r k)) (x : Order r) :
    ∃ z : ℤ, ∑ ε : Fin m → ℤˣ, emb r ε x = z := by sorry

-- Prove2me | Theorems.hex_7a.hex_f5.Thm_Nikodym_MultiQuad_sum_emb_eq
-- name    : Nikodym.MultiQuad.sum_emb_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:15:36.543056+00:00
-- url     : https://prove2.me/theorems/7af53dd1-357d-5c96-89ee-d42d9accf53a
-- title:
--   Multi Quad: sum emb eq
-- statement:
--   Blueprint K04: `∑ ε, σ_ε(x) = 2 ^ m c_∅(x)`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Basis.lean#L235-L239
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Basis.lean#L235-L239

import Definitions.hex_59.hex_f7.Def_Nikodym_MultiQuadratic_Order
import Definitions.hex_8a.hex_fd.Def_Nikodym_MultiQuadratic_Kummer
import Definitions.hex_5b.hex_19.Def_Nikodym_MultiQuadratic_Basis
set_option autoImplicit true
open Finset
open scoped symmDiff
open Nikodym Nikodym.MultiQuad
noncomputable section
variable {m : ℕ} {r : Fin m → ℕ}

theorem Nikodym.MultiQuad.sum_emb_eq (hr1 : ∀ j, 1 < r j) (hsq : ∀ j, Squarefree (r j))
    (hcop : ∀ j k, j ≠ k → Nat.Coprime (r j) (r k)) (x : Order r) :
    ∑ ε : Fin m → ℤˣ, emb r ε x = 2 ^ m * ((monoBasis hr1 hsq hcop).repr x ∅ : ℝ) := by sorry

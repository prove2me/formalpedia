-- Prove2me | Theorems.hex_83.hex_9d.Thm_Nikodym_MultiQuad_normInt_eq_prod
-- name    : Nikodym.MultiQuad.normInt_eq_prod
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:20:18.604051+00:00
-- url     : https://prove2.me/theorems/839df9e6-ac5f-50da-bccf-c3bb23090445
-- title:
--   Multi Quad: norm Int eq prod
-- statement:
--   Blueprint K05: `N(x) = ∏ ε, σ_ε(x)`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Norm.lean#L94-L100
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Norm.lean#L94-L100

import Definitions.hex_5b.hex_19.Def_Nikodym_MultiQuadratic_Basis
import Definitions.hex_29.hex_6e.Def_Nikodym_MultiQuadratic_Legendre
import Definitions.hex_a1.hex_26.Def_Nikodym_MultiQuadratic_Norm
set_option autoImplicit true
open Finset
open Nikodym Nikodym.MultiQuad
noncomputable section
variable {m : ℕ} {r : Fin m → ℕ}

theorem Nikodym.MultiQuad.normInt_eq_prod (hr1 : ∀ j, 1 < r j) (hsq : ∀ j, Squarefree (r j))
    (hcop : ∀ j k, j ≠ k → Nat.Coprime (r j) (r k)) (x : Order r) :
    (normInt hr1 hsq hcop x : ℝ) = ∏ ε : Fin m → ℤˣ, emb r ε x := by sorry

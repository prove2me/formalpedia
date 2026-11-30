-- Prove2me | Theorems.hex_71.hex_99.Thm_Nikodym_MultiQuad_exists_int_nm
-- name    : Nikodym.MultiQuad.exists_int_nm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:36:42.591238+00:00
-- url     : https://prove2.me/theorems/7199b5ed-0cae-5680-a2de-01af3c335093
-- title:
--   Multi Quad: exists int nm
-- statement:
--   Blueprint K05: the conjugate norm is an integer.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Norm.lean#L88-L91
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Norm.lean#L88-L91

import Definitions.hex_5b.hex_19.Def_Nikodym_MultiQuadratic_Basis
import Definitions.hex_29.hex_6e.Def_Nikodym_MultiQuadratic_Legendre
import Definitions.hex_a1.hex_26.Def_Nikodym_MultiQuadratic_Norm
set_option autoImplicit true
open Finset
open Nikodym Nikodym.MultiQuad
noncomputable section
variable {m : ℕ} {r : Fin m → ℕ}

theorem Nikodym.MultiQuad.exists_int_nm (hr1 : ∀ j, 1 < r j) (hsq : ∀ j, Squarefree (r j))
    (hcop : ∀ j k, j ≠ k → Nat.Coprime (r j) (r k)) (x : Order r) :
    ∃ N : ℤ, nm r x = (N : Order r) := by sorry

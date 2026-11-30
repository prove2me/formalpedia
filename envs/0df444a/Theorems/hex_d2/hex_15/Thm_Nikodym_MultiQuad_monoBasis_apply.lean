-- Prove2me | Theorems.hex_d2.hex_15.Thm_Nikodym_MultiQuad_monoBasis_apply
-- name    : Nikodym.MultiQuad.monoBasis_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:59:32.238828+00:00
-- url     : https://prove2.me/theorems/d215b417-699c-5af1-b43e-0d0ff7c1cf48
-- title:
--   Multi Quad: mono Basis apply
-- statement:
--   Blueprint K03: the basis vectors are the monomials.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Basis.lean#L67-L70
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Basis.lean#L67-L70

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

theorem Nikodym.MultiQuad.monoBasis_apply (hr1 : ∀ j, 1 < r j) (hsq : ∀ j, Squarefree (r j))
    (hcop : ∀ j k, j ≠ k → Nat.Coprime (r j) (r k)) (S : Finset (Fin m)) :
    monoBasis hr1 hsq hcop S = mono r S := by sorry

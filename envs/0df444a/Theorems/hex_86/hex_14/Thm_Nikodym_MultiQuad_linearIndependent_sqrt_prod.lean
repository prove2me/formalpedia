-- Prove2me | Theorems.hex_86.hex_14.Thm_Nikodym_MultiQuad_linearIndependent_sqrt_prod
-- name    : Nikodym.MultiQuad.linearIndependent_sqrt_prod
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:35:44.697861+00:00
-- url     : https://prove2.me/theorems/86148c51-f0eb-5b36-9824-0529efae399c
-- title:
--   Multi Quad: linear Independent sqrt prod
-- statement:
--   Blueprint K01. For pairwise coprime squarefree `r j > 1`, the family
--   `S ↦ √(∏_{j ∈ S} r j)` indexed by `Finset (Fin m)` is linearly independent over `ℚ`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Kummer.lean#L339-L385
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Kummer.lean#L339-L385

import Mathlib
import Definitions.hex_8a.hex_fd.Def_Nikodym_MultiQuadratic_Kummer
set_option autoImplicit true
open Finset
open Nikodym Nikodym.MultiQuad
variable {m : ℕ} {r : Fin m → ℕ}

theorem Nikodym.MultiQuad.linearIndependent_sqrt_prod
    (hr1 : ∀ j, 1 < r j) (hsq : ∀ j, Squarefree (r j))
    (hcop : ∀ j k, j ≠ k → Nat.Coprime (r j) (r k)) :
    LinearIndependent ℚ (fun S : Finset (Fin m) => Real.sqrt (∏ j ∈ S, (r j : ℝ))) := by sorry

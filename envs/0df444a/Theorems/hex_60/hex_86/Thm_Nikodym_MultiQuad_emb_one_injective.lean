-- Prove2me | Theorems.hex_60.hex_86.Thm_Nikodym_MultiQuad_emb_one_injective
-- name    : Nikodym.MultiQuad.emb_one_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:03:24.797317+00:00
-- url     : https://prove2.me/theorems/6086414c-7805-5a00-8a49-d0f85275882d
-- title:
--   Multi Quad: emb one injective
-- statement:
--   Blueprint K03: the embedding `σ₁ : 𝒪_r → ℝ` is injective.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Basis.lean#L38-L46
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Basis.lean#L38-L46

import Definitions.hex_59.hex_f7.Def_Nikodym_MultiQuadratic_Order
import Definitions.hex_8a.hex_fd.Def_Nikodym_MultiQuadratic_Kummer
import Definitions.hex_5b.hex_19.Def_Nikodym_MultiQuadratic_Basis
set_option autoImplicit true
open Finset
open scoped symmDiff
open Nikodym Nikodym.MultiQuad
noncomputable section
variable {m : ℕ} {r : Fin m → ℕ}

theorem Nikodym.MultiQuad.emb_one_injective (hr1 : ∀ j, 1 < r j) (hsq : ∀ j, Squarefree (r j))
    (hcop : ∀ j k, j ≠ k → Nat.Coprime (r j) (r k)) : Function.Injective (emb r 1) := by sorry

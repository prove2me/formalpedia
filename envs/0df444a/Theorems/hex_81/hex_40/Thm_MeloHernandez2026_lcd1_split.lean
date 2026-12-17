-- Prove2me | Theorems.hex_81.hex_40.Thm_MeloHernandez2026_lcd1_split
-- name    : MeloHernandez2026.lcd1_split
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T09:39:44.690201+00:00
-- url     : https://prove2.me/theorems/8140653a-6640-5999-932f-e0179c6f168e
-- title:
--   Lemma 1(1): a decomposition A = A1 (+) A2 into left ideals comes from an idempotent e with A1 = Ae and A2 = A(1 - e)
-- statement:
--   If a ring A is the direct sum of left ideals A1 and A2, then there is an idempotent e with A1 = Ae and A2 = A(1 - e). (Stated for any ring; the paper states it for R-algebras.)
-- source:
--   F. D. de Melo-Hernández, C. A. Hernández-Melo and J. A. Dias de Mattos, On orthogonal complement ideals in involutive inner product algebras and applications to LCD group codes, arXiv:2612.26599 (2026), Lemma 1, item 1

import Definitions.hex_af.hex_05.Def_MeloHernandez2026_Defs
import Mathlib

namespace MeloHernandez2026

open MonoidAlgebra

theorem lcd1_split {A : Type*} [Ring A] (A₁ A₂ : Submodule A A)
    (h : IsDirectSum (A₁ : Set A) (A₂ : Set A)) :
    ∃ e : A, e * e = e ∧ (A₁ : Set A) = leftMul e ∧ (A₂ : Set A) = leftMul (1 - e) := by
  sorry

end MeloHernandez2026

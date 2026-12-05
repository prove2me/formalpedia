-- Prove2me | Theorems.hex_a6.hex_11.Thm_WeilConjectures_Etale_exists_eq_of_isIntegral_localization
-- name    : WeilConjectures.Etale.exists_eq_of_isIntegral_localization
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:42:07.099668+00:00
-- url     : https://prove2.me/theorems/a611b0be-568f-5ecf-af85-5f5cabeca67b
-- title:
--   Integral closure is preserved by localization of the base
-- statement:
--   Let $B\to F$ be such that every element of $F$ integral over $B$ comes from $B$, $S\subseteq B$ multiplicative, $B_S=S^{-1}B$ and $F_S=S^{-1}F$. Every element of $F_S$ integral over $B_S$ comes from $B_S$.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 36.11 (tag 0307): integral closure commutes with localization, p. 77. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false

theorem WeilConjectures.Etale.exists_eq_of_isIntegral_localization
    {B F BS FS : Type*} [CommRing B] [CommRing F] [CommRing BS] [CommRing FS]
    [Algebra B F] [Algebra B BS] [Algebra B FS] [Algebra F FS] [Algebra BS FS]
    [IsScalarTower B F FS] [IsScalarTower B BS FS]
    (S : Submonoid B) [IsLocalization S BS] [IsLocalization (Algebra.algebraMapSubmonoid F S) FS]
    (hB : ∀ f : F, IsIntegral B f → ∃ b : B, algebraMap B F b = f)
    (x : FS) (hx : IsIntegral BS x) : ∃ y : BS, algebraMap BS FS y = x := by sorry

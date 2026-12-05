-- Prove2me | Theorems.hex_b8.hex_f0.Thm_WeilConjectures_Etale_isPullback_iterated
-- name    : WeilConjectures.Etale.isPullback_iterated
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:57:42.176378+00:00
-- url     : https://prove2.me/theorems/b8f04146-8a37-5173-ab76-c7b2fd93ccaf
-- title:
--   An iterated fibre product is a fibre product
-- statement:
--   For morphisms $f_1:W_0\to W$, $f_2:W\to X$, $f_3:X\to T$ and $g:T'\to T$, the scheme $W_0\times_W(W\times_X(X\times_TT'))$, with its projections to $W_0$ and to $T'$, is a fibre product of $f_3\circ f_2\circ f_1$ and $g$.
-- source:
--   Stacks Project, chapter Categories (chapter PDF compiled 2026-07-14), Section 6 (Fibre products), pasting of cartesian squares, p. 9–10. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem WeilConjectures.Etale.isPullback_iterated {W₀ W X T T' : Scheme.{0}} (f₁ : W₀ ⟶ W) (f₂ : W ⟶ X)
    (f₃ : X ⟶ T) (g : T' ⟶ T) :
    IsPullback (pullback.fst f₁ (pullback.fst f₂ (pullback.fst f₃ g)))
      (pullback.snd f₁ (pullback.fst f₂ (pullback.fst f₃ g)) ≫
        pullback.snd f₂ (pullback.fst f₃ g) ≫ pullback.snd f₃ g) (f₁ ≫ f₂ ≫ f₃) g := by sorry

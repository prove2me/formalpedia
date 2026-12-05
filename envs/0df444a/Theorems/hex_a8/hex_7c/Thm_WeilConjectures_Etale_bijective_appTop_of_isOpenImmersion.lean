-- Prove2me | Theorems.hex_a8.hex_7c.Thm_WeilConjectures_Etale_bijective_appTop_of_isOpenImmersion
-- name    : WeilConjectures.Etale.bijective_appTop_of_isOpenImmersion
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:41:31.330168+00:00
-- url     : https://prove2.me/theorems/a87c839a-1961-55ac-9662-b1abc163017d
-- title:
--   Global sections through an open immersion
-- statement:
--   Let $j:Z\to X$ be an open immersion. If restriction from $X$ to the image of $j$ is bijective on sections, then $\Gamma(X,\mathcal O)\to\Gamma(Z,\mathcal O)$ is bijective.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing

theorem WeilConjectures.Etale.bijective_appTop_of_isOpenImmersion {Z X : Scheme.{0}} (j : Z ⟶ X) [IsOpenImmersion j]
    (h : Function.Bijective (X.presheaf.map (homOfLE (le_top : j.opensRange ≤ ⊤)).op)) :
    Function.Bijective j.appTop := by sorry

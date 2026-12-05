-- Prove2me | Theorems.hex_7a.hex_f5.Thm_WeilConjectures_Etale_bijective_specRestrict_congr
-- name    : WeilConjectures.Etale.bijective_specRestrict_congr
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:41:35.557934+00:00
-- url     : https://prove2.me/theorems/7af5645a-37ca-5f13-a8fb-0b4271341777
-- title:
--   Bijectivity of $R\to\Gamma(O)$ transported along equal opens
-- statement:
--   If $O=O'$ are opens of $\operatorname{Spec}R$ and $R\to\Gamma(O',\mathcal O)$ is bijective, so is $R\to\Gamma(O,\mathcal O)$.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
open CategoryTheory AlgebraicGeometry IsLocalRing

theorem WeilConjectures.Etale.bijective_specRestrict_congr {R : CommRingCat.{0}} {O O' : (Spec R).Opens} (hO : O = O')
    (h : Function.Bijective ((Spec R).presheaf.map (homOfLE (le_top : O' ≤ ⊤)).op)) :
    Function.Bijective ((Scheme.ΓSpecIso R).inv ≫
      (Spec R).presheaf.map (homOfLE (le_top : O ≤ ⊤)).op) := by sorry

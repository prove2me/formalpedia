-- Prove2me | Theorems.hex_70.hex_dc.Thm_WeilConjectures_Etale_bijective_restrict_congr
-- name    : WeilConjectures.Etale.bijective_restrict_congr
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:41:33.171313+00:00
-- url     : https://prove2.me/theorems/70dc2705-4de3-51bf-90f8-198f19384a91
-- title:
--   Bijectivity of restriction transported along equal opens
-- statement:
--   If $O=O'$ are opens of $X$ and restriction $\Gamma(X)\to\Gamma(O')$ is bijective, so is $\Gamma(X)\to\Gamma(O)$.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing

theorem WeilConjectures.Etale.bijective_restrict_congr {X : Scheme.{0}} {O O' : X.Opens} (hO : O = O')
    (h : Function.Bijective (X.presheaf.map (homOfLE (le_top : O' ≤ ⊤)).op)) :
    Function.Bijective (X.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op) := by sorry

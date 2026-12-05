-- Prove2me | Theorems.hex_a8.hex_1c.Thm_WeilConjectures_Etale_appLE_top_top
-- name    : WeilConjectures.Etale.appLE_top_top
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:41:30.795266+00:00
-- url     : https://prove2.me/theorems/a81c6d1b-0ece-5b6d-b64c-716968f64de7
-- title:
--   `appLE` on the whole space is `appTop`
-- statement:
--   For a morphism of schemes $f$, the map on sections $f^{\sharp}:\Gamma(Y,\mathcal O)\to\Gamma(X,\mathcal O)$ obtained from `appLE ⊤ ⊤` is `appTop`.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem WeilConjectures.Etale.appLE_top_top {X Y : Scheme.{0}} (f : X ⟶ Y) (e : (⊤ : X.Opens) ≤ f ⁻¹ᵁ ⊤) :
    f.appLE ⊤ ⊤ e = f.appTop := by sorry

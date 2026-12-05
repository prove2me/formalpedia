-- Prove2me | Theorems.hex_4b.hex_d4.Thm_WeilConjectures_Etale_bijective_sigmaiota_appTop
-- name    : WeilConjectures.Etale.bijective_sigmaiota_appTop
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:41:34.936743+00:00
-- url     : https://prove2.me/theorems/4bd429f8-99de-5f5f-912c-b9ce006ca44d
-- title:
--   Global sections of a coproduct
-- statement:
--   For a family of schemes $(g_i)$, $\Gamma(\coprod_ig_i,\mathcal O)\to\prod_i\Gamma(g_i,\mathcal O)$ is bijective.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem WeilConjectures.Etale.bijective_sigmaiota_appTop {ι : Type} (g : ι → Scheme.{0}) :
    Function.Bijective (fun b : Γ(∐ g, ⊤) ↦ fun i ↦ (Sigma.ι g i).appTop b) := by sorry

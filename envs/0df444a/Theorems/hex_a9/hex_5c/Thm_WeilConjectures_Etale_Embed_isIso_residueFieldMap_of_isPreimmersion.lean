-- Prove2me | Theorems.hex_a9.hex_5c.Thm_WeilConjectures_Etale_Embed_isIso_residueFieldMap_of_isPreimmersion
-- name    : WeilConjectures.Etale.Embed.isIso_residueFieldMap_of_isPreimmersion
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-28T17:37:59.292374+00:00
-- url     : https://prove2.me/theorems/a95cde51-6b1f-53fe-820e-f0642abbb244
-- title:
--   A preimmersion induces isomorphisms of residue fields
-- statement:
--   Let $t:T\to X$ be a preimmersion of schemes (a homeomorphism onto its image with surjective maps on stalks). For every $x\in T$ the induced map of residue fields $\kappa(t(x))\to\kappa(x)$ is an isomorphism.
-- source:
--   Auxiliary lemma of this formalization (standard algebraic geometry, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
universe u
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

theorem WeilConjectures.Etale.Embed.isIso_residueFieldMap_of_isPreimmersion {T X : Scheme.{u}} (t : T ⟶ X)
    [IsPreimmersion t] (x : T) : IsIso (t.residueFieldMap x) := by sorry

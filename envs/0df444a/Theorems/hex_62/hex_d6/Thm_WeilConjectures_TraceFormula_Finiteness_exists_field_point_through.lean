-- Prove2me | Theorems.hex_62.hex_d6.Thm_WeilConjectures_TraceFormula_Finiteness_exists_field_point_through
-- name    : WeilConjectures.TraceFormula.Finiteness.exists_field_point_through
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:01:13.8333+00:00
-- url     : https://prove2.me/theorems/62d6497d-38ea-50c1-a2e3-296e88ec90d1
-- title:
--   Points of an étale scheme over a field come from finite separable extensions
-- statement:
--   Let $K$ be a field, $W$ étale over $\operatorname{Spec}K$ and $w:\operatorname{Spec}\Omega\to W$ a point with values in a field. There are a finite separable extension $M/K$, a map $\varphi:\operatorname{Spec}M\to W$ over $K$, and $w':\operatorname{Spec}\Omega\to\operatorname{Spec}M$ with $\varphi\circ w'=w$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_55.hex_78.Def_WeilConjectures_Etale_GaloisCech

open WeilConjectures
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open WeilConjectures.Etale WeilConjectures.Etale.GaloisCech
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
variable (K : Type) [Field K]

theorem WeilConjectures.TraceFormula.Finiteness.exists_field_point_through {Ω : Type} [Field Ω] (W : (SpecK K).Etale)
    (w : Spec (CommRingCat.of Ω) ⟶ W.left) :
    ∃ (M : Type) (_ : Field M) (_ : Algebra K M) (_ : FiniteDimensional K M)
      (_ : Algebra.IsSeparable K M) (φ : etaleObj K M ⟶ W) (w' : Spec (CommRingCat.of Ω) ⟶
        (etaleObj K M).left), w' ≫ φ.left = w := by sorry

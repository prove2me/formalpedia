-- Prove2me | Theorems.hex_b1.hex_7e.Thm_WeilConjectures_Etale_subsingleton_H_of_comp_injective
-- name    : WeilConjectures.Etale.subsingleton_H_of_comp_injective
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:58:33.572246+00:00
-- url     : https://prove2.me/theorems/b17effdc-9163-511c-af2b-940e15a81b12
-- title:
--   Vanishing through an injective pullback
-- statement:
--   For $u:Z\to Y$ and $w:Y\to X$ with $(u\circ w)^*$ injective on $H^q(-,\Lambda)$: if $H^q(Y,\Lambda)$ has at most one element, so does $H^q(X,\Lambda)$.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d5.hex_e0.Def_FiniteFields_Etale_ConstantPullbackCoherence
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

theorem WeilConjectures.Etale.subsingleton_H_of_comp_injective {X Y Z : Scheme.{0}} (u : Z ⟶ Y) (w : Y ⟶ X)
    (Λ : Ab.{1}) (q : ℕ) (hinj : Function.Injective (pullbackH (u ≫ w) Λ q))
    (hY : Subsingleton (SmallEtaleCohomology Y (const Y Λ) q)) :
    Subsingleton (SmallEtaleCohomology X (const X Λ) q) := by sorry

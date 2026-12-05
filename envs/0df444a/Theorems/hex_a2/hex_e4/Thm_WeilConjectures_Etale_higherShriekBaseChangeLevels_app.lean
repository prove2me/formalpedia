-- Prove2me | Theorems.hex_a2.hex_e4.Thm_WeilConjectures_Etale_higherShriekBaseChangeLevels_app
-- name    : WeilConjectures.Etale.higherShriekBaseChangeLevels_app
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T00:37:51.484611+00:00
-- url     : https://prove2.me/theorems/a2e44bd6-b22e-5d6e-ade9-fbb412613ed5
-- title:
--   Components of the base change map on levels
-- statement:
--   The component at $\nu$ of the base change map on levels is the base change map at $\Lambda_{U,\nu}$ followed by $R^q(j',p')_!$ of $u^*\Lambda\cong\Lambda$.
--   `higherShriekBaseChange j p j' p' hJ hP q` is the base change map $v^*R^q(j,p)_!F\to R^q(j',p')_!u^*F$ for cartesian squares $hJ$ (open parts) and $hP$ (proper parts); `higherShriekBaseChangeLevels` is the same map on the levels $\Lambda_\nu$, followed by $u^*\Lambda\cong\Lambda$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.2.2 (5.2.2.1), p. 221. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_9e.hex_8a.Def_WeilConjectures_Etale_HigherShriekBaseChangeLevels

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

open WeilConjectures.PoincareDuality.CurveTr (Dsh)
variable (ℓ : ℕ) [Fact ℓ.Prime]
variable {U P Y U' P' Y' : Scheme.{0}} (j : U ⟶ P) (p : P ⟶ Y) (j' : U' ⟶ P') (p' : P' ⟶ Y')
  [IsOpenImmersion j] [IsOpenImmersion j'] {i : P' ⟶ P} {u : U' ⟶ U} {v : Y' ⟶ Y}
  (hJ : IsPullback u j' j i) (hP : IsPullback i p' p v)

theorem WeilConjectures.Etale.higherShriekBaseChangeLevels_app (q ν : ℕ) :
    (higherShriekBaseChangeLevels ℓ j p j' p' hJ hP q).app ν =
      (higherShriekBaseChange j p j' p' hJ hP q).app ((Dsh ℓ U).obj ν) ≫
        (RfShriek.higher j' p' q).map (constIso u _).hom := by sorry

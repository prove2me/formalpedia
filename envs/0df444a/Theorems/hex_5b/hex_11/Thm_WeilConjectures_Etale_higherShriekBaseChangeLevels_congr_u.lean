-- Prove2me | Theorems.hex_5b.hex_11.Thm_WeilConjectures_Etale_higherShriekBaseChangeLevels_congr_u
-- name    : WeilConjectures.Etale.higherShriekBaseChangeLevels_congr_u
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T00:37:52.352024+00:00
-- url     : https://prove2.me/theorems/5b11bf33-db2d-54ef-a134-4c98366dce3f
-- title:
--   The level base change map depends on the open square only up to equality
-- statement:
--   Let $(j,p)$ and $(j',p')$ be models over $Y$ and $Y'$, with a cartesian proper square $(i,p',p,v)$ and two cartesian open squares with maps $u_1=u_2:U'\to U$. Then the base change maps $\beta$ on the levels (`higherShriekBaseChangeLevels`) built from $u_1$ and from $u_2$ are equal.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.2.2 (5.2.2.1), p. 221. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_9e.hex_8a.Def_WeilConjectures_Etale_HigherShriekBaseChangeLevels

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

theorem WeilConjectures.Etale.higherShriekBaseChangeLevels_congr_u (ℓ : ℕ) [Fact ℓ.Prime] {U P Y U' P' Y' : Scheme.{0}}
    (j : U ⟶ P) (p : P ⟶ Y) (j' : U' ⟶ P') (p' : P' ⟶ Y') [IsOpenImmersion j] [IsOpenImmersion j']
    {i : P' ⟶ P} {u₁ u₂ : U' ⟶ U} {v : Y' ⟶ Y} (hu : u₁ = u₂)
    (hJ₁ : IsPullback u₁ j' j i) (hJ₂ : IsPullback u₂ j' j i) (hP : IsPullback i p' p v) (q : ℕ) :
    higherShriekBaseChangeLevels ℓ j p j' p' hJ₁ hP q = higherShriekBaseChangeLevels ℓ j p j' p' hJ₂ hP q := by sorry

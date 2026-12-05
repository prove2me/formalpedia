-- Prove2me | Theorems.hex_c1.hex_44.Thm_WeilConjectures_PoincareDuality_AcycLocal_diesLocally_A1_one
-- name    : WeilConjectures.PoincareDuality.AcycLocal.diesLocally_A1_one
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T02:12:10.525202+00:00
-- url     : https://prove2.me/theorems/c144d659-b5bb-5f9a-945c-c6e7a53d8790
-- title:
--   Local acyclicity of the affine line in degree one
-- statement:
--   Here $f:Y\to\operatorname{Spec}A$, $t:\operatorname{Spec}K\to\operatorname{Spec}A$ and $a$ a geometric point of $Y$; `fib t g` is the fibre $Y\times_{\operatorname{Spec}A}\operatorname{Spec}K$ of $g$ over $t$. Classes in $H^1$ of the fibres of $\mathbb A^1_A\to\operatorname{Spec}A$ with coefficients $\mathbb Z/\ell^{\nu+1}$ die locally at $a$.
-- source:
--   SGA 4, tome 3 (re-edition), Exposé XV (M. Artin), Lemme 2.5 and its proof, p. 128 (PDF p. 135): the geometric fibres of Spec A{t} over Spec A are connected, of cohomological dimension ≤ 1 and 1-aspherical. SGA 4, tome 3 (re-edition), Exposé XV (M. Artin), Lemme 2.6 and Lemme 3.1, pp. 128–129 (PDF pp. 135–136): Galois coverings of order prime to p of a geometric fibre of Spec A{t} are trivial. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_6d.hex_25.Def_WeilConjectures_PoincareDuality_AcycLocal

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.AcycLocal
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
variable (ℓ : ℕ) [Fact ℓ.Prime] (ν : ℕ) {A : Type} [CommRing A]
  [HenselianLocalRing A] [IsSepClosed (IsLocalRing.ResidueField A)] [IsNoetherianRing A]
  (hA : HasFiniteTypeModel A) (hℓ : IsUnit (ℓ : A))
  {K : Type} [Field K] [IsSepClosed K] (t : Spec (.of K) ⟶ Spec (.of A))
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (a : Spec (.of Ω) ⟶ Spec (.of (Polynomial A)))
  (ha₁ : IsClosed ({a default} : Set (Spec (.of (Polynomial A)))))
  (ha₂ : (a ≫ piA1 A) default = IsLocalRing.closedPoint A)
  (hK : IsAlgOver (baseK t).hom)
include hA hℓ ha₁ ha₂ hK

theorem WeilConjectures.PoincareDuality.AcycLocal.diesLocally_A1_one : DiesLocally t (piA1 A) a (Lam.{0} ℓ ν) 1 := by sorry

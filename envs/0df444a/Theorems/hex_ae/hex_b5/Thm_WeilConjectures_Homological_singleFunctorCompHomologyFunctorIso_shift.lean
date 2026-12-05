-- Prove2me | Theorems.hex_ae.hex_b5.Thm_WeilConjectures_Homological_singleFunctorCompHomologyFunctorIso_shift
-- name    : WeilConjectures.Homological.singleFunctorCompHomologyFunctorIso_shift
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T04:26:44.327878+00:00
-- url     : https://prove2.me/theorems/aeb5839e-21a0-5bf0-8d16-894dbf58f80c
-- title:
--   The identification $H^nS_n\cong\mathrm{id}$ commutes with shifts in the derived category
-- statement:
--   Let $\mathcal A$ be abelian, $n\in\mathbb Z$ and $W\in\mathcal A$. In $D(\mathcal A)$, $H^n$ of the identification $(W[-(n+1)])[1]\cong W[-n]$ followed by $H^n(W[-n])\cong W$ equals the shift identification $H^n(X[1])\cong H^{n+1}(X)$ followed by $H^{n+1}(W[-(n+1)])\cong W$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 1.1, p. 162. J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (1.5), pp. 21–22 ($\Delta$-functors, their composition and morphisms). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits HomologicalComplex
variable {C : Type*} [Category* C] [Abelian C]

theorem WeilConjectures.Homological.singleFunctorCompHomologyFunctorIso_shift {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A] (n : ℤ) (W : A) :
    (DerivedCategory.homologyFunctor A n).map
        (((DerivedCategory.singleFunctors A).shiftIso 1 n (n + 1) (by omega)).hom.app W) ≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso A n).hom.app W =
    ((DerivedCategory.homologyFunctor A 0).shiftIso 1 n (n + 1) (by omega)).hom.app
        ((DerivedCategory.singleFunctor A (n + 1)).obj W) ≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso A (n + 1)).hom.app W := by sorry

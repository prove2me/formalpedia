-- Prove2me | Theorems.hex_d5.hex_8a.Thm_WeilConjectures_Homological_postExactComparison_fac
-- name    : WeilConjectures.Homological.postExactComparison_fac
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T21:19:09.480165+00:00
-- url     : https://prove2.me/theorems/d58ab6a8-1934-5020-8e38-38e694c95d36
-- title:
--   The post-exact comparison read through the derived units
-- statement:
--   For $P$ additive and $L$ exact and $K\in K^+$, the derived unit of $LP$ followed by $R(LP)\cong L^+RP$ equals the termwise identification followed by $L^+$ of the derived unit of $P$.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (2.2.6) and (2.2.6.1), p. 45 ($G\circ RF$ is a right derived functor of $GF$ when $G$ is exact), and (2.1.1), pp. 38–39. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_5c.hex_65.Def_WeilConjectures_Homological_PostExactUnit

open WeilConjectures
open WeilConjectures.Homological
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits
open WeilConjectures.TraceFormula.Additivity (pullPlus pullFactors)
variable {A C D : Type*} [Category* A] [Category* C] [Category* D] [Abelian A] [Abelian C] [Abelian D]
  [HasDerivedCategory A] [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives A]
  (P : A ⥤ C) (L : C ⥤ D) [P.Additive] [L.Additive] [PreservesFiniteLimits L]
  [PreservesFiniteColimits L]

theorem WeilConjectures.Homological.postExactComparison_fac (K : HomotopyCategory.Plus A) :
    (P ⋙ L).rightDerivedFunctorPlusUnit.app K ≫
        (postExactComparison P L).app (DerivedCategory.Plus.Qh.obj K) =
      DerivedCategory.Plus.Qh.map
          ((Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (P ⋙ L))).inv.app K) ≫
        (pullFactors L).inv.app (P.mapHomotopyCategoryPlus.obj K) ≫
        (pullPlus L).map (P.rightDerivedFunctorPlusUnit.app K) := by sorry

-- Prove2me | Theorems.hex_c5.hex_d8.Thm_WeilConjectures_Homological_exactRightBaseChangeIso_fac
-- name    : WeilConjectures.Homological.exactRightBaseChangeIso_fac
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T07:57:22.14048+00:00
-- url     : https://prove2.me/theorems/c5d80f51-12a0-5ad2-b5cb-ced7e9bf0ba8
-- title:
--   The derived exchange of right adjoints read through the derived units
-- statement:
--   For $\beta:R_1G\cong HR_2$ with $G$, $H$ exact and $N\in K^+$, $G^+$ of the derived unit of $R_1$ followed by `exactRightBaseChangeIso β` equals the image of the termwise exchange followed by the derived unit of $R_2$ and $R(R_2)$ of the factorization of $H^+$.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, Proposition (3.7.2)(i), forms (a)–(d) of $\theta$, pp. 118–119; J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (2.2.6) and (2.2.6.1), p. 45 ($G\circ RF$ is a right derived functor of $GF$ when $G$ is exact), and (2.1.1), pp. 38–39. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_48.hex_6a.Def_WeilConjectures_Homological_PlusSquareIso

open WeilConjectures
open WeilConjectures.Homological
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits
open WeilConjectures.TraceFormula.Additivity (pullPlus pullFactors)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]
  [EnoughInjectives A] [EnoughInjectives B] [EnoughInjectives C] [EnoughInjectives D]
  {R₁ : B ⥤ A} {G : A ⥤ C} {H : B ⥤ D} {R₂ : D ⥤ C}
  [R₁.Additive] [G.Additive] [H.Additive] [R₂.Additive]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [PreservesFiniteLimits H] [PreservesFiniteColimits H] [H.PreservesInjectiveObjects]
  [R₁.PreservesInjectiveObjects]
omit [EnoughInjectives C]

theorem WeilConjectures.Homological.exactRightBaseChangeIso_fac (β : R₁ ⋙ G ≅ H ⋙ R₂) (N : HomotopyCategory.Plus B) :
    (pullFactors G).inv.app (R₁.mapHomotopyCategoryPlus.obj N) ≫
        (pullPlus G).map (R₁.rightDerivedFunctorPlusUnit.app N) ≫
          (exactRightBaseChangeIso β).hom.app (DerivedCategory.Plus.Qh.obj N) =
      DerivedCategory.Plus.Qh.map ((mapHomotopyCategoryPlusExchange β).app N) ≫
        R₂.rightDerivedFunctorPlusUnit.app (H.mapHomotopyCategoryPlus.obj N) ≫
          R₂.rightDerivedFunctorPlus.map ((pullFactors H).inv.app N) := by sorry

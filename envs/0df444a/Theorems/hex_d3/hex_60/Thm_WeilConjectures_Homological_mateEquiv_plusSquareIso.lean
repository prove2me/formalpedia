-- Prove2me | Theorems.hex_d3.hex_60.Thm_WeilConjectures_Homological_mateEquiv_plusSquareIso
-- name    : WeilConjectures.Homological.mateEquiv_plusSquareIso
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T07:57:24.18681+00:00
-- url     : https://prove2.me/theorems/d36044b9-681a-5a6c-b991-c955e02525ca
-- title:
--   Mates of exact adjunctions lift to $D^+$
-- statement:
--   For adjunctions $L_1\dashv R_1$, $L_2\dashv R_2$ with exact left adjoints, exact $G$, $H$ ($H$ preserving injectives), $\alpha:GL_2\cong L_1H$ and $\beta$ its mate, the mate of `plusSquareIso α` for the derived adjunctions $L_i^+\dashv RR_i$ is `exactRightBaseChangeIso β`.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.3.5)–(3.3.7), pp. 90–91 (conjugate maps, characterized by units and counits); J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.6.10), p. 115; J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, Proposition (3.7.2)(i), forms (a)–(d) of $\theta$, pp. 118–119. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_48.hex_6a.Def_WeilConjectures_Homological_PlusSquareIso

open WeilConjectures
open WeilConjectures.Homological
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits


set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]
  [EnoughInjectives A] [EnoughInjectives B] [EnoughInjectives C] [EnoughInjectives D]
  {L₁ : A ⥤ B} {R₁ : B ⥤ A} {L₂ : C ⥤ D} {R₂ : D ⥤ C} {G : A ⥤ C} {H : B ⥤ D}
  [L₁.Additive] [R₁.Additive] [L₂.Additive] [R₂.Additive] [G.Additive] [H.Additive]
  [PreservesFiniteLimits L₁] [PreservesFiniteColimits L₁]
  [PreservesFiniteLimits L₂] [PreservesFiniteColimits L₂]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [PreservesFiniteLimits H] [PreservesFiniteColimits H] [H.PreservesInjectiveObjects]
  [R₁.PreservesInjectiveObjects]
  (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
omit [EnoughInjectives C]

theorem WeilConjectures.Homological.mateEquiv_plusSquareIso (α : G ⋙ L₂ ≅ L₁ ⋙ H) (β : R₁ ⋙ G ≅ H ⋙ R₂)
    (hβ : mateEquiv adj₁ adj₂ α.hom = β.hom) :
    mateEquiv (exactLeftDerivedRightAdjunction adj₁) (exactLeftDerivedRightAdjunction adj₂)
      (plusSquareIso α).hom = (exactRightBaseChangeIso β).hom := by sorry

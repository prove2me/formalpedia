-- Prove2me | Theorems.hex_af.hex_72.Thm_WeilConjectures_Homological_baseChangeHomology_topReadShiftIso
-- name    : WeilConjectures.Homological.baseChangeHomology_topReadShiftIso
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T09:59:57.377946+00:00
-- url     : https://prove2.me/theorems/af72cd6f-4e28-5116-8b53-21bb90bb0d14
-- title:
--   The top reading shift identification commutes with the cohomological base change maps
-- statement:
--   In the abstract setting, $L_2$ of `topReadShiftIso P e d` followed by the base change map in degrees $(0,2d)$ equals the base change map in degrees $(e,e+2d)$ followed by `topReadShiftIso P' e d`.
--   Abstract setting: adjunctions $L_1\dashv R_1$, $L_2\dashv R_2$ with exact left adjoints, additive $P$, $P'$ with right derived functors on $D^+$, and $\varepsilon:R_1P\cong P'R_2$; `baseChangeHomology … i k N` is the induced map $L_2H^kRP(N[-i])\to H^kRP'(L_1N[-i])$.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, Proposition (3.7.2)(i), forms (a)–(d) of $\theta$, pp. 118–119; J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (1.5), pp. 21–22 ($\Delta$-functors, their composition and morphisms). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_22.hex_bc.Def_WeilConjectures_Homological_BaseChangeHomology
import Definitions.hex_07.hex_5a.Def_WeilConjectures_Homological_TopReadShiftIso

open WeilConjectures
open WeilConjectures.Homological
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Homological


variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]
  [EnoughInjectives A] [EnoughInjectives B] [EnoughInjectives D]
  {L₁ : A ⥤ B} {R₁ : B ⥤ A} {L₂ : C ⥤ D} {R₂ : D ⥤ C} {P : A ⥤ C} {P' : B ⥤ D}
  [L₁.Additive] [R₁.Additive] [L₂.Additive] [R₂.Additive] [P.Additive] [P'.Additive]
  [PreservesFiniteLimits L₁] [PreservesFiniteColimits L₁]
  [PreservesFiniteLimits L₂] [PreservesFiniteColimits L₂]
  [R₁.PreservesInjectiveObjects] [P'.PreservesInjectiveObjects]

theorem WeilConjectures.Homological.baseChangeHomology_topReadShiftIso (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    (ε : R₁ ⋙ P ≅ P' ⋙ R₂) (e d : ℕ) (N : A) :
    L₂.map ((topReadShiftIso P e d).hom.app N) ≫ baseChangeHomology adj₁ adj₂ ε 0 (2 * (d : ℤ)) N =
      baseChangeHomology adj₁ adj₂ ε e ((e : ℤ) + 2 * (d : ℤ)) N ≫
        (topReadShiftIso P' e d).hom.app (L₁.obj N) := by sorry

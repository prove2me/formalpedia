-- Prove2me | Theorems.hex_6a.hex_00.Thm_WeilConjectures_Homological_postExactComparison_comp_exactLeftDerivedBaseChange
-- name    : WeilConjectures.Homological.postExactComparison_comp_exactLeftDerivedBaseChange
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T07:54:11.587844+00:00
-- url     : https://prove2.me/theorems/6a00da3a-4be9-51a8-9aa3-43d55ddd4c4e
-- title:
--   The derived base change map through the post-exact comparison
-- statement:
--   In the abstract setting, the comparison $R(L_2P)\cong L_2^+RP$ followed by the derived base change map equals the map $\rho(L_1,\gamma)$ induced by the mate $\gamma$ of $\varepsilon$ on the categories of objects.
--   Abstract setting: adjunctions $L_1\dashv R_1$, $L_2\dashv R_2$ with exact left adjoints, additive $P$, $P'$ with right derived functors on $D^+$, and $\varepsilon:R_1P\cong P'R_2$; `exactLeftDerivedBaseChange` is the induced derived base change map $L_2^+\circ RP\to RP'\circ L_1^+$, and `baseChangeHomology … i k N` the induced map $L_2H^kRP(N[-i])\to H^kRP'(L_1N[-i])$.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (2.2.6) and (2.2.6.1), p. 45 ($G\circ RF$ is a right derived functor of $GF$ when $G$ is exact), and (2.1.1), pp. 38–39; J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, Proposition (3.7.2)(i), forms (a)–(d) of $\theta$, pp. 118–119. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ef.hex_04.Def_WeilConjectures_Homological_ExactLeftDerivedBaseChange
import Definitions.hex_5c.hex_65.Def_WeilConjectures_Homological_PostExactUnit

open WeilConjectures
open WeilConjectures.Homological
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits
open WeilConjectures.TraceFormula.Additivity (rho)
variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]
  [EnoughInjectives A] [EnoughInjectives B] [EnoughInjectives D]
  {L₁ : A ⥤ B} {R₁ : B ⥤ A} {L₂ : C ⥤ D} {R₂ : D ⥤ C} {P : A ⥤ C} {P' : B ⥤ D}
  [L₁.Additive] [R₁.Additive] [L₂.Additive] [R₂.Additive] [P.Additive] [P'.Additive]
  [PreservesFiniteLimits L₁] [PreservesFiniteColimits L₁]
  [PreservesFiniteLimits L₂] [PreservesFiniteColimits L₂]
  [R₁.PreservesInjectiveObjects] [P'.PreservesInjectiveObjects]

theorem WeilConjectures.Homological.postExactComparison_comp_exactLeftDerivedBaseChange (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    (ε : R₁ ⋙ P ≅ P' ⋙ R₂) :
    postExactComparison P L₂ ≫ exactLeftDerivedBaseChange adj₁ adj₂ ε =
      rho L₁ ((mateEquiv adj₁ adj₂).symm ε.hom) := by sorry

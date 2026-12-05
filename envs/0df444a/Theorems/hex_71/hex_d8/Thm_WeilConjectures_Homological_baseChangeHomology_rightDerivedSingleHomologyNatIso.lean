-- Prove2me | Theorems.hex_71.hex_d8.Thm_WeilConjectures_Homological_baseChangeHomology_rightDerivedSingleHomologyNatIso
-- name    : WeilConjectures.Homological.baseChangeHomology_rightDerivedSingleHomologyNatIso
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T10:00:03.513423+00:00
-- url     : https://prove2.me/theorems/71d801da-f6b7-5807-a1fe-93d49173672e
-- title:
--   The shifted reading commutes with the cohomological base change maps
-- statement:
--   In the abstract setting, $L_2$ of the reading $H^{i+q}RP(N[-i])\cong H^qRP(N[0])$ followed by the base change map in degrees $(0,q)$ equals the base change map in degrees $(i,i+q)$ followed by the reading for $P'$ at $L_1N$.
--   Abstract setting: adjunctions $L_1\dashv R_1$, $L_2\dashv R_2$ with exact left adjoints, additive $P$, $P'$ with right derived functors on $D^+$, and $\varepsilon:R_1P\cong P'R_2$; `exactLeftDerivedBaseChange` is the induced derived base change map $L_2^+\circ RP\to RP'\circ L_1^+$, and `baseChangeHomology … i k N` the induced map $L_2H^kRP(N[-i])\to H^kRP'(L_1N[-i])$.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, Proposition (3.7.2)(i), forms (a)–(d) of $\theta$, pp. 118–119; J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (1.5), pp. 21–22 ($\Delta$-functors, their composition and morphisms). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_22.hex_bc.Def_WeilConjectures_Homological_BaseChangeHomology
import Definitions.hex_35.hex_c8.Def_WeilConjectures_PoincareDuality_TraceFKDerivedSingleNat

open WeilConjectures
open WeilConjectures.Homological
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits

open WeilConjectures.PoincareDuality.TraceFK (rightDerivedSingleHomologyNatIso)
variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]
  [EnoughInjectives A] [EnoughInjectives B] [EnoughInjectives D]
  {L₁ : A ⥤ B} {R₁ : B ⥤ A} {L₂ : C ⥤ D} {R₂ : D ⥤ C} {P : A ⥤ C} {P' : B ⥤ D}
  [L₁.Additive] [R₁.Additive] [L₂.Additive] [R₂.Additive] [P.Additive] [P'.Additive]
  [PreservesFiniteLimits L₁] [PreservesFiniteColimits L₁]
  [PreservesFiniteLimits L₂] [PreservesFiniteColimits L₂]
  [R₁.PreservesInjectiveObjects] [P'.PreservesInjectiveObjects]

theorem WeilConjectures.Homological.baseChangeHomology_rightDerivedSingleHomologyNatIso (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    (ε : R₁ ⋙ P ≅ P' ⋙ R₂) (i q : ℕ) (N : A) :
    L₂.map ((rightDerivedSingleHomologyNatIso P i q).hom.app N) ≫
        baseChangeHomology adj₁ adj₂ ε 0 q N =
      baseChangeHomology adj₁ adj₂ ε i (i + q) N ≫
        (rightDerivedSingleHomologyNatIso P' i q).hom.app (L₁.obj N) := by sorry

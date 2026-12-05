-- Prove2me | Theorems.hex_68.hex_39.Thm_WeilConjectures_Homological_resolutionBaseChange_extend
-- name    : WeilConjectures.Homological.resolutionBaseChange_extend
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T03:25:35.491872+00:00
-- url     : https://prove2.me/theorems/6839a890-660f-568a-b839-14de4596b3e4
-- title:
--   The termwise base change map on resolutions commutes with extension from $\mathbb N$ to $\mathbb Z$
-- statement:
--   In the abstract setting, the termwise mate followed by $P'(\psi)$ on the $\mathbb Z$-indexed resolutions is the extension of the same map on the $\mathbb N$-indexed resolutions.
--   Abstract setting: adjunctions $L_1\dashv R_1$, $L_2\dashv R_2$ with exact left adjoints, additive functors $P$, $P'$ with right derived functors on $D^+$, and an exchange isomorphism $\varepsilon:R_1P\cong P'R_2$; `exactLeftDerivedBaseChange adj₁ adj₂ ε` is the induced derived base change map $L_2^+\circ RP\to RP'\circ L_1^+$ (the mate of the derived exchange).
-- source:
--   No published statement of this exact form was found in SGA 4, SGA 4½, Freitag–Kiehl or the Stacks Project; auxiliary lemma of this formalization. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_1c.hex_66.Def_WeilConjectures_TraceFormula_ExactFunctorExtClass

open WeilConjectures WeilConjectures.TraceFormula
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
open WeilConjectures.TraceFormula.Proj (ψZ extendMapG)
variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]
  [EnoughInjectives A] [EnoughInjectives B] [EnoughInjectives D]
  {L₁ : A ⥤ B} {R₁ : B ⥤ A} {L₂ : C ⥤ D} {R₂ : D ⥤ C} {P : A ⥤ C} {P' : B ⥤ D}
  [L₁.Additive] [R₁.Additive] [L₂.Additive] [R₂.Additive] [P.Additive] [P'.Additive]
  [PreservesFiniteLimits L₁] [PreservesFiniteColimits L₁]
  [PreservesFiniteLimits L₂] [PreservesFiniteColimits L₂]
  [R₁.PreservesInjectiveObjects] [P'.PreservesInjectiveObjects]
  (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (ε : R₁ ⋙ P ≅ P' ⋙ R₂)
  {X : A} (R : InjectiveResolution X) (R' : InjectiveResolution (L₁.obj X))
  (ψ : (L₁.mapHomologicalComplex _).obj R.cocomplex ⟶ R'.cocomplex)
  (hψ : L₁.map (R.ι.f 0) ≫ ψ.f 0 = R'.ι.f 0)
omit [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]
  [EnoughInjectives A] [EnoughInjectives B] [EnoughInjectives D] [R₁.Additive] [R₂.Additive]
  [PreservesFiniteLimits L₁] [PreservesFiniteColimits L₁]
  [PreservesFiniteLimits L₂] [PreservesFiniteColimits L₂]
  [R₁.PreservesInjectiveObjects] [P'.PreservesInjectiveObjects]

theorem WeilConjectures.Homological.resolutionBaseChange_extend :
    ((NatTrans.mapHomologicalComplex ((mateEquiv adj₁ adj₂).symm ε.hom) (ComplexShape.up ℤ)).app
          R.cochainComplex ≫
        (P'.mapHomologicalComplex (ComplexShape.up ℤ)).map (ψZ L₁ R R' ψ)) ≫
      extendMapG P' ComplexShape.embeddingUpNat
        (𝟙 ((P'.mapHomologicalComplex _).obj R'.cocomplex)) =
    extendMapG (P ⋙ L₂) ComplexShape.embeddingUpNat
        (𝟙 ((L₂.mapHomologicalComplex _).obj ((P.mapHomologicalComplex _).obj R.cocomplex))) ≫
      HomologicalComplex.extendMap
        ((NatTrans.mapHomologicalComplex ((mateEquiv adj₁ adj₂).symm ε.hom) (ComplexShape.up ℕ)).app
            R.cocomplex ≫ (P'.mapHomologicalComplex (ComplexShape.up ℕ)).map ψ)
        ComplexShape.embeddingUpNat := by sorry

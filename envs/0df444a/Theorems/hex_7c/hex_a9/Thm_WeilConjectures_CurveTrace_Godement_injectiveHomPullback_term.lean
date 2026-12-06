-- Prove2me | Theorems.hex_7c.hex_a9.Thm_WeilConjectures_CurveTrace_Godement_injectiveHomPullback_term
-- name    : WeilConjectures.CurveTrace.Godement.injectiveHomPullback_term
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-05T14:54:28.241087+00:00
-- url     : https://prove2.me/theorems/7ca98397-f24d-5540-9203-15074a529c7f
-- title:
--   Termwise formula for the pullback of Hom cochains into an injective resolution
-- statement:
--   Let $f:X\to Y$ be an isomorphism of schemes and $A$ an abelian sheaf on the small étale site of $Y$, with chosen injective resolution $I^\bullet$. For every degree $q$ and every cochain $z$ of degree $q$ from $\mathbb Z_Y[0]$ to $I^\bullet$, the pullback map on Hom cochains sends $z$ to the cochain from $\mathbb Z_X[0]$ obtained by composing the identification $\mathbb Z_X\cong f^*\mathbb Z_Y$, the pullback $f^*z$, and the comparison map $f^*I^q\to I_X^q$ to the chosen injective resolution of $f^*A$.
-- source:
--   The Stacks Project, Derived Categories, Lemma 13.27.2 (Tag 06XR). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_28.hex_33.Def_WeilConjectures_CurveTrace_MapComplexCompRefl
import Definitions.hex_4b.hex_13.Def_WeilConjectures_CurveTrace_PerfectCompactSupportDerived
import Definitions.hex_6a.hex_c1.Def_WeilConjectures_CurveTrace_PerfectCompactSupportFunctor
import Definitions.hex_6f.hex_e8.Def_WeilConjectures_CurveTrace_PerfectCompactSupportModel
import Definitions.hex_6b.hex_9a.Def_WeilConjectures_CurveTrace_PerfectGodementFamilyAcyclic
import Definitions.hex_65.hex_26.Def_WeilConjectures_CurveTrace_PerfectGodementPullbackSections
import Definitions.hex_d6.hex_42.Def_WeilConjectures_CurveTrace_PerfectInjectiveSectionsPullback
import Definitions.hex_0f.hex_d7.Def_WeilConjectures_Etale_P1BaseChangeStalk
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

set_option autoImplicit false
open WeilConjectures.CurveTrace.Godement
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale HomologicalComplex
open CochainComplex HomComplex WeilConjectures.Etale

theorem WeilConjectures.CurveTrace.Godement.injectiveHomPullback_term {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f] (A : SmallEtaleAbelianSheaf Y) (q : ℤ)
    (z : Cochain ((singleFunctor (SmallEtaleAbelianSheaf Y) 0).obj (integralSheaf Y))
      (CompactSupportModel.resolution A).cochainComplex q) :
    ((injectiveHomPullback f A).f q).hom z =
      Cochain.fromSingleMk
        ((constIso f (AddCommGrpCat.of (ULift.{1} ℤ))).inv ≫
          (smallEtalePullback f).map ((Cochain.fromSingleEquiv (zero_add q)) z) ≫
          (injectivePullbackCoefficientMap f A).f q) (zero_add q) := by sorry

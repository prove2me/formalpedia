-- Prove2me | Theorems.hex_71.hex_aa.Thm_WeilConjectures_CurveTrace_Godement_injectiveHomPullback_cohomology
-- name    : WeilConjectures.CurveTrace.Godement.injectiveHomPullback_cohomology
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-05T16:11:05.981148+00:00
-- url     : https://prove2.me/theorems/71aa5315-d7ee-5cb8-b3a7-12069fa0fcb3
-- title:
--   The pullback of Hom complexes into injective resolutions computes the pullback of Ext classes
-- statement:
--   Let $f:X\to Y$ be an isomorphism of schemes and $A$ an abelian sheaf on the small étale site of $Y$. For every $q\ge0$ and every degree $q$ class $v$ of the complex $\mathrm{Hom}^\bullet(\mathbb Z_Y, I^\bullet(A))$, the image of $v$ under the pullback map to $\mathrm{Hom}^\bullet(\mathbb Z_X, I^\bullet(f^*A))$, read as a class in $\mathrm{Ext}^q(\mathbb Z_X, f^*A)$, equals the pullback $f^*$ of the Ext class of $v$, composed with the identification $\mathbb Z_X\cong f^*\mathbb Z_Y$.
-- source:
--   Elementary (Ext groups computed as cohomology of Hom complexes into an injective resolution, and their pullback along an isomorphism of schemes); no published statement was used. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_e8.hex_64.Def_FiniteFields_Etale_ExactPullback
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_66.hex_91.Def_WeilConjectures_CurveTrace_CocycleFunctorMap
import Definitions.hex_8a.hex_03.Def_WeilConjectures_CurveTrace_CocycleSingleFunctorTerms
import Definitions.hex_48.hex_36.Def_WeilConjectures_CurveTrace_ExactFunctorCocycle
import Definitions.hex_91.hex_a4.Def_WeilConjectures_CurveTrace_ExactMappedCocycleFactors
import Definitions.hex_0b.hex_3d.Def_WeilConjectures_CurveTrace_ExtCocyclePrecomp
import Definitions.hex_d9.hex_b8.Def_WeilConjectures_CurveTrace_InjectiveCoefficientMaps
import Definitions.hex_cf.hex_59.Def_WeilConjectures_CurveTrace_InjectiveFunctorResolution
import Definitions.hex_6f.hex_e8.Def_WeilConjectures_CurveTrace_PerfectCompactSupportModel
import Definitions.hex_ac.hex_b7.Def_WeilConjectures_CurveTrace_PerfectEtalePullbackExtCocycle
import Definitions.hex_6b.hex_9a.Def_WeilConjectures_CurveTrace_PerfectGodementFamilyAcyclic
import Definitions.hex_71.hex_8c.Def_WeilConjectures_CurveTrace_PerfectInjectivePullbackCocycle
import Definitions.hex_d6.hex_42.Def_WeilConjectures_CurveTrace_PerfectInjectiveSectionsPullback
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances
import Definitions.hex_0f.hex_d7.Def_WeilConjectures_Etale_P1BaseChangeStalk
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

set_option autoImplicit false
open WeilConjectures.CurveTrace.Godement
open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale
open CochainComplex HomComplex WeilConjectures.Etale

theorem WeilConjectures.CurveTrace.Godement.injectiveHomPullback_cohomology {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f] (A : SmallEtaleAbelianSheaf Y) (q : ℕ)
    (v : (CompactSupportModel.globalComplex A).homology (q : ℤ)) :
    CompactSupportModel.globalCohomologyEquiv ((smallEtalePullback f).obj A) q
        (HomologicalComplex.homologyMap (injectiveHomPullback f A) (q : ℤ) v) =
      (Ext.mk₀ (constIso f (AddCommGrpCat.of (ULift.{1} ℤ))).inv).comp
        ((CompactSupportModel.globalCohomologyEquiv A q v).mapExactFunctor
          (smallEtalePullback f)) (zero_add q) := by sorry

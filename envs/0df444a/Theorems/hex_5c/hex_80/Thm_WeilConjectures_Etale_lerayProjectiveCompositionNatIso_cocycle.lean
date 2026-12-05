-- Prove2me | Theorems.hex_5c.hex_80.Thm_WeilConjectures_Etale_lerayProjectiveCompositionNatIso_cocycle
-- name    : WeilConjectures.Etale.lerayProjectiveCompositionNatIso_cocycle
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T15:59:07.261249+00:00
-- url     : https://prove2.me/theorems/5c809701-6f30-5a66-872d-226e72e66f7b
-- title:
--   Cocycle condition for the Leray composition isomorphisms
-- statement:
--   Let $K$ be perfect and $X\to Y_1\to Y_2\to S$ with models $(j,p)$ of the composite $X\to S$, $(v_1,s_1)$ of $X\to Y_1$, $(k_1,q_1)$ of $Y_1\to S$, $(v_2,s_2)$ of $Y_1\to Y_2$, $(i_3,r_3)$ of $Y_2\to S$ and $(v_{12},s_{12})$ of $X\to Y_2$, all with locally projective proper parts and the compatibilities `hA`–`hD`. For every Leray level diagram $E$, the two decompositions of $R(pj)_!$ into $R(v_1,s_1)_!$, $R(v_2,s_2)_!$, $R(i_3,r_3)_!$ obtained from `lerayProjectiveCompositionNatIso` (first through $(k_1,q_1)$, or first through $(v_{12},s_{12})$) agree, up to associators.
--   `lerayProjectiveCompositionNatIso w j p k q i r` is the Leray composition isomorphism $R(pj)_!\cong R(k,q)_!\circ R(i,r)_!$ on $D^+$ (on a Leray level diagram) for models $(j,p)$ of $X\to S$, $(i,r)$ of $X\to Y$, $(k,q)$ of $Y\to S$ with $pj=qkri$ and locally projective proper parts over a perfect field $K$; `lerayIndependentNatIso` is the change-of-model isomorphism.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.8 (i), pp. 216–219; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.5–5.1.6 (iii) and 5.1.8 (i), pp. 215–219, and 3.3.2, p. 195. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_68.hex_c1.Def_FiniteFields_Etale_HenselianEtaleEquivalence_IntegralClosureComponentHeavy
import Definitions.hex_93.hex_b6.Def_WeilConjectures_ArtinApprox_AlgPSHeavy6
import Definitions.hex_c7.hex_44.Def_WeilConjectures_ArtinApprox_ApproximationPropertyHeavy2
import Definitions.hex_a4.hex_75.Def_WeilConjectures_ArtinApprox_ChainRuleHeavy2
import Definitions.hex_02.hex_9e.Def_WeilConjectures_ArtinApprox_FormalOrderSubstitution
import Definitions.hex_0e.hex_73.Def_WeilConjectures_ArtinApprox_FormalRegularHeavy
import Definitions.hex_c2.hex_f9.Def_WeilConjectures_ArtinApprox_JacobianFormallySmooth
import Definitions.hex_9f.hex_a0.Def_WeilConjectures_ArtinApprox_Lemma512GenericHeavy
import Definitions.hex_6e.hex_2e.Def_WeilConjectures_ArtinApprox_Lemma512Heavy
import Definitions.hex_0a.hex_83.Def_WeilConjectures_ArtinApprox_Lemma512RestrictHeavy
import Definitions.hex_9d.hex_8d.Def_WeilConjectures_ArtinApprox_PolyCoeffsHeavy2
import Definitions.hex_32.hex_9a.Def_WeilConjectures_ArtinApprox_ReductionCauchyHeavy2
import Definitions.hex_20.hex_f1.Def_WeilConjectures_ArtinApprox_SepReductionHeavy2
import Definitions.hex_20.hex_3f.Def_WeilConjectures_ArtinApprox_TougeronHeavy
import Definitions.hex_9c.hex_a6.Def_WeilConjectures_Etale_AbsoluteIntegralClosureKillingHeavy1
import Definitions.hex_4c.hex_01.Def_WeilConjectures_Etale_ConstructibleGeneratorsHeavy
import Definitions.hex_3e.hex_d9.Def_WeilConjectures_Etale_FinPointRadHeavy
import Definitions.hex_55.hex_f3.Def_WeilConjectures_Etale_FiniteApproximationEmbeddingHeavy3
import Definitions.hex_eb.hex_3e.Def_WeilConjectures_Etale_FiniteEtaleSplittingHeavy1
import Definitions.hex_66.hex_3c.Def_WeilConjectures_Etale_FinitePushforwardEmbeddingHeavy1
import Definitions.hex_f7.hex_32.Def_WeilConjectures_Etale_FinitePushforwardExactHeavy
import Definitions.hex_7a.hex_5b.Def_WeilConjectures_Etale_FiniteSplitResidueFieldsPolynomial
import Definitions.hex_64.hex_00.Def_WeilConjectures_Etale_FiniteStrataStratificationHeavy1
import Definitions.hex_f2.hex_26.Def_WeilConjectures_Etale_HenselNoethPairHeavy
import Definitions.hex_e7.hex_d1.Def_WeilConjectures_Etale_HenselNoethStrictHeavy
import Definitions.hex_44.hex_50.Def_WeilConjectures_Etale_HenselianIdemFiniteHeavy
import Definitions.hex_39.hex_c1.Def_WeilConjectures_Etale_HenselianLocallyConstantSectionsHeavy1
import Definitions.hex_fa.hex_1f.Def_WeilConjectures_Etale_LambdaInjKillHeavy1
import Definitions.hex_75.hex_e9.Def_WeilConjectures_Etale_P1VanishChartHeavy1
import Definitions.hex_bf.hex_cb.Def_WeilConjectures_Etale_PreimmersionPointLiftHeavy
import Definitions.hex_06.hex_52.Def_WeilConjectures_Etale_QuotientDomainVanishingHeavy
import Definitions.hex_de.hex_e6.Def_WeilConjectures_Etale_SmallGeneratorsHeavy
import Definitions.hex_59.hex_90.Def_WeilConjectures_Etale_SplitCoversHeavy
import Definitions.hex_93.hex_ab.Def_WeilConjectures_Etale_StalkBaseChangeSecHeavy1
import Definitions.hex_d4.hex_42.Def_WeilConjectures_Etale_StalkBaseChangeSecHeavy2
import Definitions.hex_c3.hex_f6.Def_WeilConjectures_Etale_StalkBaseChangeThmHeavy
import Definitions.hex_7b.hex_c0.Def_WeilConjectures_Etale_StalkInjectivitySpreadHeavy2
import Definitions.hex_c2.hex_91.Def_WeilConjectures_Etale_StalkwiseInjectivityHeavy
import Definitions.hex_13.hex_bb.Def_WeilConjectures_Etale_SubalgebraPushforwardEmbeddingHeavy3
import Definitions.hex_45.hex_89.Def_WeilConjectures_Etale_TorsionClassKillingHeavy1
import Definitions.hex_cc.hex_4d.Def_WeilConjectures_Etale_TorsionClassKillingHeavy2
import Definitions.hex_35.hex_c1.Def_WeilConjectures_Etale_TorsorH1Heavy
import Definitions.hex_ef.hex_21.Def_WeilConjectures_HigherDirectImage_CurveRadIntHeavy
import Definitions.hex_3a.hex_39.Def_WeilConjectures_P1Proper_ApproxE6StrictHeavy1
import Definitions.hex_34.hex_94.Def_WeilConjectures_P1Proper_AssemblyVanishHeavy
import Definitions.hex_10.hex_d8.Def_WeilConjectures_P1Proper_EtalenessModuloPowers1
import Definitions.hex_e7.hex_25.Def_WeilConjectures_P1Proper_EtalenessModuloPowers2
import Definitions.hex_c0.hex_30.Def_WeilConjectures_P1Proper_LimitDescentGlobalHeavy
import Definitions.hex_a4.hex_b5.Def_WeilConjectures_P1Proper_StalkClosedHeavy1
import Definitions.hex_ef.hex_8f.Def_WeilConjectures_P1Proper_StrictDescentHeavy2
import Definitions.hex_0c.hex_95.Def_WeilConjectures_P1Proper_StrictDescentLevelHeavy2
import Definitions.hex_33.hex_e2.Def_WeilConjectures_P1Proper_TensorBaseChangeLimitHeavy1
import Definitions.hex_71.hex_eb.Def_WeilConjectures_P1Proper_TensorBaseChangeLimitHeavy2
import Definitions.hex_ea.hex_33.Def_WeilConjectures_P1Proper_TorsorClassHeavy2
import Definitions.hex_6f.hex_5f.Def_WeilConjectures_PoincareDuality_TraceFKLerayProjectiveCompositionNatHeavy
import Definitions.hex_12.hex_59.Def_WeilConjectures_TraceFormula_AdditivityProjStalkHeavy
import Definitions.hex_1e.hex_a4.Def_WeilConjectures_TraceFormula_FinitenessNoethClosedBCHeavy1
import Definitions.hex_c7.hex_6f.Def_WeilConjectures_TraceFormula_GlueFibrationRfHeavy1
import Definitions.hex_e2.hex_01.Def_WeilConjectures_TraceFormula_GlueFibrationRfHeavy2
import Definitions.hex_c6.hex_5f.Def_WeilConjectures_TraceFormula_GlueFibrationRfVanishHeavy1
import Definitions.hex_6d.hex_46.Def_WeilConjectures_TraceFormula_GlueFibrationRfVanishHeavy2
import Definitions.hex_65.hex_ba.Def_WeilConjectures_TraceFormula_ProjBCHomologyHeavy
import Definitions.hex_fe.hex_9d.Def_WeilConjectures_TraceFormula_ProjBCQuasiIsoHeavy1
import Definitions.hex_a8.hex_3b.Def_WeilConjectures_TraceFormula_ProjBCQuasiIsoHeavy3
import Definitions.hex_63.hex_ea.Def_WeilConjectures_TraceFormula_ProjDevissageGEHeavy
import Definitions.hex_02.hex_ac.Def_WeilConjectures_TraceFormula_ProjESurjPtsHeavy4
import Definitions.hex_70.hex_f5.Def_WeilConjectures_TraceFormula_ProjESurjPtsHeavy6
import Definitions.hex_50.hex_c6.Def_WeilConjectures_TraceFormula_ProjP1BaseChangeHeavy
import Definitions.hex_ff.hex_c3.Def_WeilConjectures_TraceFormula_ProjP1PointsHeavy
import Definitions.hex_3d.hex_d9.Def_WeilConjectures_TraceFormula_ProjPNGoodHeavy3
import Definitions.hex_11.hex_8b.Def_WeilConjectures_TraceFormula_ProjResGlueHeavy
import Definitions.hex_01.hex_7e.Def_WeilConjectures_TraceFormula_ProjTorsionRqHeavy
import Theorems.hex_39.hex_ea.Thm_WeilConjectures_Etale_lerayLevelDiagram_comp_shriek
import Mathlib

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality.TraceFK (lerayShriekAb LerayLevelDiagram lerayProjectiveCompositionNatIso)
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

theorem WeilConjectures.Etale.lerayProjectiveCompositionNatIso_cocycle {K : Type} [Field K] [PerfectField K]
    {X Y₁ Y₂ S P Q₁ M₃ A₁ A₂ A₁₂ : Scheme.{0}} (w : S ⟶ Spec (.of K))
    (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) [IsProper p]
    (k₁ : Y₁ ⟶ Q₁) [IsOpenImmersion k₁] (q₁ : Q₁ ⟶ S) [IsProper q₁]
    (i₃ : Y₂ ⟶ M₃) [IsOpenImmersion i₃] (r₃ : M₃ ⟶ S) [IsProper r₃]
    (v₁ : X ⟶ A₁) [IsOpenImmersion v₁] (s₁ : A₁ ⟶ Y₁) [IsProper s₁]
    (v₂ : Y₁ ⟶ A₂) [IsOpenImmersion v₂] (s₂ : A₂ ⟶ Y₂) [IsProper s₂]
    (v₁₂ : X ⟶ A₁₂) [IsOpenImmersion v₁₂] (s₁₂ : A₁₂ ⟶ Y₂) [IsProper s₁₂]
    [LocallyOfFiniteType (p ≫ w)] [LocallyOfFiniteType (q₁ ≫ w)] [LocallyOfFiniteType (r₃ ≫ w)]
    [TopologicalSpace.NoetherianSpace X] [TopologicalSpace.NoetherianSpace Y₁]
    (hp : LocallyProjective K p) (hq₁ : LocallyProjective K q₁) (hr₃ : LocallyProjective K r₃)
    (hs₁ : LocallyProjective K s₁) (hs₂ : LocallyProjective K s₂) (hs₁₂ : LocallyProjective K s₁₂)
    (hA : j ≫ p = ((v₁ ≫ s₁) ≫ k₁) ≫ q₁) (hB : k₁ ≫ q₁ = ((v₂ ≫ s₂) ≫ i₃) ≫ r₃)
    (hC : j ≫ p = ((v₁₂ ≫ s₁₂) ≫ i₃) ≫ r₃) (hD : v₁₂ ≫ s₁₂ = ((v₁ ≫ s₁) ≫ v₂) ≫ s₂)
    {D : Type*} [Category* D] (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X))
    (hE : LerayLevelDiagram E) :
    lerayProjectiveCompositionNatIso w j p k₁ q₁ v₁ s₁ hp hq₁ hs₁ hA E hE ≪≫
        (Functor.associator E (lerayShriekAb v₁ s₁) (lerayShriekAb k₁ q₁)).symm ≪≫
        lerayProjectiveCompositionNatIso w k₁ q₁ i₃ r₃ v₂ s₂ hq₁ hr₃ hs₂ hB (E ⋙ lerayShriekAb v₁ s₁)
          (lerayLevelDiagram_comp_shriek v₁ s₁ E hE) =
      lerayProjectiveCompositionNatIso w j p i₃ r₃ v₁₂ s₁₂ hp hr₃ hs₁₂ hC E hE ≪≫
        (Functor.associator E (lerayShriekAb v₁₂ s₁₂) (lerayShriekAb i₃ r₃)).symm ≪≫
        Functor.isoWhiskerRight
          (lerayProjectiveCompositionNatIso (i₃ ≫ (r₃ ≫ w)) v₁₂ s₁₂ v₂ s₂ v₁ s₁ hs₁₂ hs₂ hs₁ hD E hE ≪≫
            (Functor.associator E (lerayShriekAb v₁ s₁) (lerayShriekAb v₂ s₂)).symm) (lerayShriekAb i₃ r₃) ≪≫
        Functor.associator (E ⋙ lerayShriekAb v₁ s₁) (lerayShriekAb v₂ s₂) (lerayShriekAb i₃ r₃) := by sorry

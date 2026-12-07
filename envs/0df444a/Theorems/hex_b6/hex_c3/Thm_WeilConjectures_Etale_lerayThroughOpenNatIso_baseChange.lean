-- Prove2me | Theorems.hex_b6.hex_c3.Thm_WeilConjectures_Etale_lerayThroughOpenNatIso_baseChange
-- name    : WeilConjectures.Etale.lerayThroughOpenNatIso_baseChange
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T15:59:00.479314+00:00
-- url     : https://prove2.me/theorems/b6c3f8d0-927f-5a6b-b3c2-8f9589560d09
-- title:
--   The comparison through an open subset commutes with base change
-- statement:
--   For a finite square $(t,s,b,k)$ with $b$ locally projective and its base change, the comparison through an open subset (`lerayThroughOpenNatIso`) commutes with the base change maps of the model and of the two steps.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, Lemma 5.2.4 and its proof, pp. 222–224, and 5.2.3, p. 222; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 3.3.2, p. 195. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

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
import Mathlib
import Definitions.hex_68.hex_58.Def_WeilConjectures_Etale_PushIdPlus

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Homological
open WeilConjectures.TraceFormula.Additivity (pullPlus LocallyProjective)

open private WeilConjectures.PoincareDuality.TraceFK.lerayThroughOpenNatIso from Definitions.hex_6f.hex_5f.Def_WeilConjectures_PoincareDuality_TraceFKLerayProjectiveCompositionNatHeavy
open WeilConjectures.PoincareDuality.TraceFK (lerayShriekAb LerayLevelDiagram)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.Etale.derivedBaseChange_preservesInjective
variable {k : Type} [Field k] [PerfectField k]
  {X T P Q Y S X' T' P' Q' Y' S' : Scheme.{0}} {t : T ⟶ P} [IsOpenImmersion t] {s : T ⟶ Y} {b : P ⟶ Q}
  [IsProper b] {kk : Y ⟶ Q} [IsOpenImmersion kk] {v : X ⟶ T} [IsOpenImmersion v] {q : Q ⟶ S}
  {t' : T' ⟶ P'} [IsOpenImmersion t'] {s' : T' ⟶ Y'} {b' : P' ⟶ Q'} [IsProper b'] {kk' : Y' ⟶ Q'}
  [IsOpenImmersion kk'] {v' : X' ⟶ T'} [IsOpenImmersion v'] {q' : Q' ⟶ S'}
  {vX : X' ⟶ X} {vT : T' ⟶ T} {vP : P' ⟶ P} {vQ : Q' ⟶ Q} {vY : Y' ⟶ Y} {vS : S' ⟶ S}
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.lerayThroughOpenNatIso_baseChange (hb : LocallyProjective k b) (hb' : LocallyProjective k b')
    (H : IsPullback t s b kk) (H' : IsPullback t' s' b' kk') (hv : IsPullback vX v' v vT)
    (htP : IsPullback vT t' t vP) (hk : IsPullback vY kk' kk vQ) (wb : vP ≫ b = b' ≫ vQ)
    (ws : vT ≫ s = s' ≫ vY) (wq : vQ ≫ q = q' ≫ vS) (wbq : vP ≫ (b ≫ q) = (b' ≫ q') ≫ vS)
    {D : Type*} [Category* D]
    (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) (hE : LerayLevelDiagram E)
    (hE' : LerayLevelDiagram (E ⋙ pullPlus (smallEtalePullback vX))) (x : D) :
    (pullPlus (smallEtalePullback vS)).map
        ((WeilConjectures.PoincareDuality.TraceFK.lerayThroughOpenNatIso t s b hb kk H v q E hE).hom.app x) ≫
        (lerayShriekBaseChange hk wq).app ((lerayShriekAb v s).obj (E.obj x)) ≫
        (lerayShriekAb kk' q').map ((lerayShriekBaseChange hv ws).app (E.obj x)) =
      (lerayShriekBaseChange (hv.paste_vert htP) wbq).app (E.obj x) ≫
        (WeilConjectures.PoincareDuality.TraceFK.lerayThroughOpenNatIso t' s' b' hb' kk' H' v' q'
          (E ⋙ pullPlus (smallEtalePullback vX)) hE').hom.app x := by sorry

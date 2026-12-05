-- Prove2me | Theorems.hex_8d.hex_dc.Thm_WeilConjectures_Etale_lerayConstantLevelsNatIso_baseChange
-- name    : WeilConjectures.Etale.lerayConstantLevelsNatIso_baseChange
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T23:26:34.610267+00:00
-- url     : https://prove2.me/theorems/8ddcd481-b9e9-5d46-922e-f832fcd59b50
-- title:
--   The constant-level Leray identification commutes with base change
-- statement:
--   For models over $A$ and $A'$ related by cartesian squares, the identification of constant levels in the Leray corner (`lerayConstantLevelsNatIso`) commutes with base change, through $v_X^*\Lambda_X\cong\Lambda_{X'}$ and the base change maps of the steps.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, Lemma 5.2.4 and its proof, pp. 222–224; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, Lemma 5.2.3, p. 222, and 3.3.2, p. 195. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_5e.hex_94.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexShriekConstructibleHeavy
import Definitions.hex_74.hex_89.Def_WeilConjectures_Etale_CohColimEtaleHeavy2
import Definitions.hex_8d.hex_41.Def_WeilConjectures_Etale_DimClosureHeavy
import Definitions.hex_23.hex_af.Def_WeilConjectures_Etale_EtalePointDataHeavy
import Definitions.hex_b5.hex_ad.Def_WeilConjectures_Etale_GaloisCechHeavy
import Definitions.hex_82.hex_ec.Def_WeilConjectures_Etale_RfShriekAbsoluteHeavy
import Definitions.hex_5c.hex_50.Def_WeilConjectures_Etale_RfShriekProjHeavy
import Definitions.hex_b9.hex_c0.Def_WeilConjectures_Etale_RfShriekStalkHeavy
import Definitions.hex_93.hex_ab.Def_WeilConjectures_Etale_StalkBaseChangeSecHeavy1
import Definitions.hex_c3.hex_f6.Def_WeilConjectures_Etale_StalkBaseChangeThmHeavy
import Definitions.hex_99.hex_1c.Def_WeilConjectures_GaloisCohomology_AmitsurComplexHeavy
import Definitions.hex_15.hex_85.Def_WeilConjectures_GaloisCohomology_InflationHeavy
import Definitions.hex_e9.hex_fd.Def_WeilConjectures_HigherDirectImage_CurveAlgHeavy
import Definitions.hex_53.hex_15.Def_WeilConjectures_HigherDirectImage_CurveClosedHeavy4
import Definitions.hex_2e.hex_3f.Def_WeilConjectures_HigherDirectImage_CurveDivMVHeavy10
import Mathlib
import Definitions.hex_ff.hex_53.Def_WeilConjectures_HigherDirectImage_CurveExtSecHeavy
import Definitions.hex_ad.hex_1d.Def_WeilConjectures_HigherDirectImage_CurveGenusHeavy
import Definitions.hex_57.hex_28.Def_WeilConjectures_HigherDirectImage_CurveH2GenHeavy
import Definitions.hex_ef.hex_21.Def_WeilConjectures_HigherDirectImage_CurveRadIntHeavy
import Definitions.hex_a6.hex_1f.Def_WeilConjectures_HigherDirectImage_SpLiftHeavy
import Definitions.hex_d0.hex_6f.Def_WeilConjectures_HigherDirectImage_SpStalkHeavy2
import Definitions.hex_6c.hex_05.Def_WeilConjectures_PoincareDuality_TraceFKLerayConstantLevelsNatHeavy
import Definitions.hex_04.hex_07.Def_WeilConjectures_PoincareDuality_TraceFKTopEdgeRightDerivedHeavy
import Definitions.hex_c1.hex_34.Def_WeilConjectures_TraceFormula_CorollaryPNHcConstrHeavy
import Definitions.hex_8f.hex_f6.Def_WeilConjectures_TraceFormula_CorollaryPNHcGeomHeavy1
import Definitions.hex_2b.hex_47.Def_WeilConjectures_TraceFormula_CorollaryPNHcGeomHeavy2
import Definitions.hex_44.hex_c7.Def_WeilConjectures_TraceFormula_CorollaryPNHcHyperHeavy
import Definitions.hex_17.hex_5d.Def_WeilConjectures_TraceFormula_CorollaryPNHcReduceHeavy2
import Definitions.hex_89.hex_44.Def_WeilConjectures_TraceFormula_CorollaryRqMainHeavy3
import Definitions.hex_f4.hex_d1.Def_WeilConjectures_TraceFormula_FinitenessCdCurveColimHeavy
import Definitions.hex_a6.hex_55.Def_WeilConjectures_TraceFormula_FinitenessCdCurveLerayHeavy1
import Definitions.hex_19.hex_91.Def_WeilConjectures_TraceFormula_FinitenessCdCurveLerayHeavy4
import Definitions.hex_81.hex_cf.Def_WeilConjectures_TraceFormula_FinitenessCdCurveTorsionHeavy
import Definitions.hex_d8.hex_f0.Def_WeilConjectures_TraceFormula_FinitenessCoverGlue2Heavy3
import Definitions.hex_de.hex_24.Def_WeilConjectures_TraceFormula_FinitenessCoverIsomHeavy1
import Definitions.hex_6a.hex_64.Def_WeilConjectures_TraceFormula_FinitenessDevissageMainHeavy1
import Definitions.hex_3a.hex_1d.Def_WeilConjectures_TraceFormula_FinitenessDevissageMainHeavy2
import Definitions.hex_0f.hex_e7.Def_WeilConjectures_TraceFormula_FinitenessDevissageMidCoeffHeavy
import Definitions.hex_fc.hex_e4.Def_WeilConjectures_TraceFormula_FinitenessDevissageMidHeavy2
import Definitions.hex_39.hex_99.Def_WeilConjectures_TraceFormula_FinitenessDevissageMidIsoHeavy1
import Definitions.hex_0e.hex_a9.Def_WeilConjectures_TraceFormula_FinitenessDevissageTraceHeavy2
import Definitions.hex_ac.hex_94.Def_WeilConjectures_TraceFormula_FinitenessDevissageTraceHeavy4
import Definitions.hex_38.hex_cb.Def_WeilConjectures_TraceFormula_FinitenessFiniteGenericHeavy1
import Definitions.hex_2d.hex_31.Def_WeilConjectures_TraceFormula_FinitenessFiniteGenericHeavy2
import Definitions.hex_d2.hex_c2.Def_WeilConjectures_TraceFormula_FinitenessFiniteIsoHeavy1
import Definitions.hex_d7.hex_d7.Def_WeilConjectures_TraceFormula_FinitenessFiniteNoethHeavy2
import Definitions.hex_1e.hex_a4.Def_WeilConjectures_TraceFormula_FinitenessNoethClosedBCHeavy1
import Definitions.hex_e1.hex_aa.Def_WeilConjectures_TraceFormula_FinitenessNoethClosedBCHeavy2
import Definitions.hex_cb.hex_77.Def_WeilConjectures_TraceFormula_FinitenessNoethClosedResHeavy
import Definitions.hex_cb.hex_fc.Def_WeilConjectures_TraceFormula_FinitenessNoethGenericHeavy2
import Definitions.hex_74.hex_05.Def_WeilConjectures_TraceFormula_FinitenessNoethGenericHeavy3
import Definitions.hex_f0.hex_39.Def_WeilConjectures_TraceFormula_FinitenessNoethGenericHeavy4
import Definitions.hex_b7.hex_06.Def_WeilConjectures_TraceFormula_FinitenessNormalNagataRingHeavy
import Definitions.hex_3c.hex_f3.Def_WeilConjectures_TraceFormula_FinitenessRadGenAssemblyHeavy1
import Definitions.hex_6e.hex_fa.Def_WeilConjectures_TraceFormula_FinitenessRadGenAssemblyHeavy3
import Definitions.hex_2c.hex_d5.Def_WeilConjectures_TraceFormula_FinitenessRadGenAssemblyHeavy4
import Definitions.hex_f4.hex_fb.Def_WeilConjectures_TraceFormula_FinitenessRadGenAssemblyHeavy5
import Definitions.hex_2b.hex_8c.Def_WeilConjectures_TraceFormula_FinitenessRadGenChartHeavy
import Definitions.hex_18.hex_43.Def_WeilConjectures_TraceFormula_FinitenessRadGenDescentHeavy1
import Definitions.hex_a0.hex_8b.Def_WeilConjectures_TraceFormula_FinitenessRadGenDescentHeavy2
import Definitions.hex_8e.hex_f9.Def_WeilConjectures_TraceFormula_FinitenessRadGenDescentHeavy3
import Definitions.hex_c0.hex_46.Def_WeilConjectures_TraceFormula_FinitenessRadPushMainHeavy1
import Definitions.hex_9f.hex_40.Def_WeilConjectures_TraceFormula_FinitenessRadPushMainHeavy3
import Definitions.hex_96.hex_65.Def_WeilConjectures_TraceFormula_FinitenessRadicialBCHeavy
import Definitions.hex_79.hex_d4.Def_WeilConjectures_TraceFormula_FinitenessRadicialFrobHeavy2
import Definitions.hex_42.hex_a9.Def_WeilConjectures_TraceFormula_FinitenessSteinGenAssemblyHeavy
import Definitions.hex_71.hex_c4.Def_WeilConjectures_TraceFormula_FinitenessSteinGenShrinkHeavy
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
import Definitions.hex_68.hex_58.Def_WeilConjectures_Etale_PushIdPlus

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Homological
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)

open WeilConjectures.PoincareDuality.TraceFK (exactPlusHomologyNatIso exactPlusSingleNatIso lerayShriekAb lerayConstantLevelsNatIso derivedShriekHigher)

open WeilConjectures.PoincareDuality (CurveTr.Dsh CurveTr.Lseq)
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.Etale.derivedBaseChange_preservesInjective
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.lerayConstantLevelsNatIso_baseChange {K : Type} [Field K] [PerfectField K]
    {X Y S P Q M X' Y' S' P' Q' M' : Scheme.{0}}
    (w : S ⟶ Spec (.of K)) (w' : S' ⟶ Spec (.of K))
    {j : X ⟶ P} [IsOpenImmersion j] {p : P ⟶ S} [IsProper p]
    {k : Y ⟶ Q} [IsOpenImmersion k] {q : Q ⟶ S} [IsProper q]
    {i : X ⟶ M} [IsOpenImmersion i] {r : M ⟶ Y} [IsProper r]
    {j' : X' ⟶ P'} [IsOpenImmersion j'] {p' : P' ⟶ S'} [IsProper p']
    {k' : Y' ⟶ Q'} [IsOpenImmersion k'] {q' : Q' ⟶ S'} [IsProper q']
    {i' : X' ⟶ M'} [IsOpenImmersion i'] {r' : M' ⟶ Y'} [IsProper r']
    [LocallyOfFiniteType (p ≫ w)] [LocallyOfFiniteType (q ≫ w)]
    [LocallyOfFiniteType (p' ≫ w')] [LocallyOfFiniteType (q' ≫ w')]
    [TopologicalSpace.NoetherianSpace X] [TopologicalSpace.NoetherianSpace X']
    [IsLocallyNoetherian S] [IsLocallyNoetherian S'] [IsLocallyNoetherian Y] [IsLocallyNoetherian Y']
    (hp : LocallyProjective K p) (hq : LocallyProjective K q) (hr : LocallyProjective K r)
    (h : j ≫ p = ((i ≫ r) ≫ k) ≫ q)
    (hp' : LocallyProjective K p') (hq' : LocallyProjective K q') (hr' : LocallyProjective K r')
    (h' : j' ≫ p' = ((i' ≫ r') ≫ k') ≫ q')
    {vX : X' ⟶ X} {vP : P' ⟶ P} {vQ : Q' ⟶ Q} {vY : Y' ⟶ Y} {vM : M' ⟶ M} {vS : S' ⟶ S}
    (hj : IsPullback vX j' j vP) (hk : IsPullback vY k' k vQ) (hi : IsPullback vX i' i vM)
    (wP : vP ≫ p = p' ≫ vS) (wQ : vQ ≫ q = q' ≫ vS) (wR : vM ≫ r = r' ≫ vY)
    (d e ℓ : ℕ) [Fact ℓ.Prime]
    (hd : ∀ s : S, topologicalKrullDim ↥((k ≫ q).base ⁻¹' {s}) ≤ d)
    (hd' : ∀ s : S', topologicalKrullDim ↥((k' ≫ q').base ⁻¹' {s}) ≤ d)
    (he : ∀ y : Y, topologicalKrullDim ↥((i ≫ r).base ⁻¹' {y}) ≤ e)
    (he' : ∀ y : Y', topologicalKrullDim ↥((i' ≫ r').base ⁻¹' {y}) ≤ e)
    (hY : IsUnit (ℓ : Γ(Y, ⊤))) (hY' : IsUnit (ℓ : Γ(Y', ⊤)))
    (hS : IsUnit (ℓ : Γ(S, ⊤))) (hS' : IsUnit (ℓ : Γ(S', ⊤)))
    (cl : CurveTr.Dsh ℓ X ⋙ derivedShriekHigher j p (2 * ((d : ℤ) + (e : ℤ))) ≅
      CurveTr.Dsh ℓ X ⋙ derivedShriekHigher i r (2 * (e : ℤ)) ⋙ derivedShriekHigher k q (2 * (d : ℤ)))
    (hcl : cl = lerayConstantLevelsNatIso w j p k q i r hp hq hr h d e ℓ hd he hY hS)
    (cl' : CurveTr.Dsh ℓ X' ⋙ derivedShriekHigher j' p' (2 * ((d : ℤ) + (e : ℤ))) ≅
      CurveTr.Dsh ℓ X' ⋙ derivedShriekHigher i' r' (2 * (e : ℤ)) ⋙ derivedShriekHigher k' q' (2 * (d : ℤ)))
    (hcl' : cl' = lerayConstantLevelsNatIso w' j' p' k' q' i' r' hp' hq' hr' h' d e ℓ hd' he' hY' hS')
    (ν : ℕ) :
    (smallEtalePullback vS).map (cl.hom.app ν) ≫
        (exactPlusHomologyNatIso (smallEtalePullback vS) (2 * (d : ℤ))).inv.app
          ((lerayShriekAb k q).obj ((DerivedCategory.Plus.singleFunctor _ 0).obj
            ((derivedShriekHigher i r (2 * (e : ℤ))).obj ((CurveTr.Dsh ℓ X).obj ν)))) ≫
        (DerivedCategory.Plus.homologyFunctor _ (2 * (d : ℤ))).map
          ((lerayShriekBaseChange hk wQ).app ((DerivedCategory.Plus.singleFunctor _ 0).obj
              ((derivedShriekHigher i r (2 * (e : ℤ))).obj ((CurveTr.Dsh ℓ X).obj ν))) ≫
            (lerayShriekAb k' q').map ((exactPlusSingleNatIso (smallEtalePullback vY) 0).hom.app
              ((derivedShriekHigher i r (2 * (e : ℤ))).obj ((CurveTr.Dsh ℓ X).obj ν)))) ≫
        (derivedShriekHigher k' q' (2 * (d : ℤ))).map
          (((exactPlusHomologyNatIso (smallEtalePullback vY) (2 * (e : ℤ))).inv.app
              ((lerayShriekAb i r).obj ((DerivedCategory.Plus.singleFunctor _ 0).obj ((CurveTr.Dsh ℓ X).obj ν))) ≫
            (DerivedCategory.Plus.homologyFunctor _ (2 * (e : ℤ))).map
              ((lerayShriekBaseChange hi wR).app
                  ((DerivedCategory.Plus.singleFunctor _ 0).obj ((CurveTr.Dsh ℓ X).obj ν)) ≫
                (lerayShriekAb i' r').map ((exactPlusSingleNatIso (smallEtalePullback vX) 0).hom.app
                  ((CurveTr.Dsh ℓ X).obj ν)))) ≫
            (derivedShriekHigher i' r' (2 * (e : ℤ))).map
              ((smallEtalePullbackConstantIso vX).hom.app ((CurveTr.Lseq ℓ).obj ν))) =
      (exactPlusHomologyNatIso (smallEtalePullback vS) (2 * ((d : ℤ) + (e : ℤ)))).inv.app
          ((lerayShriekAb j p).obj ((DerivedCategory.Plus.singleFunctor _ 0).obj ((CurveTr.Dsh ℓ X).obj ν))) ≫
        (DerivedCategory.Plus.homologyFunctor _ (2 * ((d : ℤ) + (e : ℤ)))).map
          ((lerayShriekBaseChange hj wP).app ((DerivedCategory.Plus.singleFunctor _ 0).obj ((CurveTr.Dsh ℓ X).obj ν)) ≫
            (lerayShriekAb j' p').map ((exactPlusSingleNatIso (smallEtalePullback vX) 0).hom.app
              ((CurveTr.Dsh ℓ X).obj ν))) ≫
        (derivedShriekHigher j' p' (2 * ((d : ℤ) + (e : ℤ)))).map
          ((smallEtalePullbackConstantIso vX).hom.app ((CurveTr.Lseq ℓ).obj ν)) ≫
        cl'.hom.app ν := by sorry

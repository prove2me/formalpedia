-- Prove2me | Theorems.hex_5e.hex_67.Thm_WeilConjectures_Etale_nativeCorner_finiteModel_app
-- name    : WeilConjectures.Etale.nativeCorner_finiteModel_app
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T23:53:10.633507+00:00
-- url     : https://prove2.me/theorems/5e67a49c-d2d8-50ce-9b5b-c9ec79b313e2
-- title:
--   Components of the native corner of the finite model
-- statement:
--   For the finite model ($d=1$, $e=0$), the native corner at $\nu$ is the inverse base change, $H^2$ of the Leray composition on $\Lambda_\nu[0]$, the top reading of $(\iota_U,\pi)$, the exchange $S_0\iota_{U!}\cong\iota_{U!}S_0$, and $R^2(\iota_U,\pi)_!$ of the finite-model identifications.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.8.1, p. 217; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.8, pp. 216–217. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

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
import Definitions.hex_f3.hex_af.Def_WeilConjectures_PoincareDuality_TraceFKFiniteLerayTruncationZeroHeavy
import Definitions.hex_79.hex_4a.Def_WeilConjectures_PoincareDuality_TraceFKLerayNativeLevelsHeavy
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
import Definitions.hex_68.hex_fc.Def_WeilConjectures_Etale_NativeCornerFiniteModelAppDefs

attribute [local instance] WeilConjectures.Etale.sq10bShriekLimits

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK
local notation "Hp" => DerivedCategory.Plus.homologyFunctor
local notation "Sp" => DerivedCategory.Plus.singleFunctor
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.nativeCorner_finiteModel_app {K : Type} [Field K] [PerfectField K] (A : Type) [CommRing A]
    [Algebra K A] (ℓ : ℕ) [Fact ℓ.Prime] {U M P : Scheme.{0}} [TopologicalSpace.NoetherianSpace U]
    (i : U ⟶ M) [IsOpenImmersion i] (t : M ⟶ P) [IsOpenImmersion t] (p : P ⟶ P1 A) [IsFinite p]
    (r : M ⟶ Spec (.of (Polynomial A))) [IsFinite r]
    [LocallyOfFiniteType ((p ≫ P1.π A) ≫ Spec.map (CommRingCat.ofHom (algebraMap K A)))]
    [LocallyOfFiniteType (P1.π A ≫ Spec.map (CommRingCat.ofHom (algebraMap K A)))]
    [IsLocallyNoetherian (Spec (.of A))] [IsLocallyNoetherian (Spec (.of (Polynomial A)))]
    (hp : LocallyProjective K (p ≫ P1.π A)) (hπ : LocallyProjective K (P1.π A)) (hr : LocallyProjective K r)
    (hfac : (i ≫ t) ≫ (p ≫ P1.π A) = ((i ≫ r) ≫ P1.ιU A) ≫ P1.π A)
    (hd : ∀ s : Spec (.of A), topologicalKrullDim ↥((P1.ιU A ≫ P1.π A).base ⁻¹' {s}) ≤ 1)
    (he : ∀ y : Spec (.of (Polynomial A)), topologicalKrullDim ↥((i ≫ r).base ⁻¹' {y}) ≤ 0)
    (hY : IsUnit (ℓ : Γ(Spec (.of (Polynomial A)), ⊤))) (hS : IsUnit (ℓ : Γ(Spec (.of A), ⊤))) (ν : ℕ) :
    letI : ∀ x, ((lerayShriekAb i r).obj ((CurveTr.Dsh ℓ U ⋙ Sp _ 0).obj x)).IsLE ((2 * 0 : ℕ) : ℤ) :=
      fun x ↦ finiteShriek_isLE i r ((CurveTr.Dsh ℓ U).obj x)
    letI : ∀ x, (((CurveTr.Dsh ℓ U ⋙ Sp _ 0) ⋙ lerayShriekAb i r).obj x).IsLE ((2 * 0 : ℕ) : ℤ) :=
      fun x ↦ finiteShriek_isLE i r ((CurveTr.Dsh ℓ U).obj x)
    (lerayNativeLevelsNatIso (Spec.map (CommRingCat.ofHom (algebraMap K A))) (i ≫ t) (p ≫ P1.π A) (P1.ιU A)
        (P1.π A) i r hp hπ hr hfac 1 0 ℓ hd he hY hS).hom.app ν =
      (shriekHigherNatIso (i ≫ t) (p ≫ P1.π A) (2 * (1 + 0))).inv.app ((CurveTr.Dsh ℓ U).obj ν) ≫
      eqToHom (congrArg (fun n ↦ (Hp (SmallEtaleAbelianSheaf (Spec (.of A))) n).obj
        ((lerayShriekAb (i ≫ t) (p ≫ P1.π A)).obj ((CurveTr.Dsh ℓ U ⋙ Sp _ 0).obj ν)))
        (by norm_num : (((2 * (1 + 0) : ℕ) : ℤ)) = ((2 * 0 : ℕ) : ℤ) + 2 * ((1 : ℕ) : ℤ))) ≫
      (Hp _ (((2 * 0 : ℕ) : ℤ) + 2 * ((1 : ℕ) : ℤ))).map
        ((lerayProjectiveCompositionNatIso (Spec.map (CommRingCat.ofHom (algebraMap K A))) (i ≫ t) (p ≫ P1.π A)
          (P1.ιU A) (P1.π A) i r hp hπ hr hfac (CurveTr.Dsh ℓ U ⋙ Sp _ 0)
          (constantLevelComplex_isLevel ℓ U)).hom.app ν) ≫
      (lerayShriekTopReadNatIso (P1.ιU A) (P1.π A) hπ 1 ℓ hd hS ((CurveTr.Dsh ℓ U ⋙ Sp _ 0) ⋙ lerayShriekAb i r)
        (2 * 0) (fun x a => constantLevelShriek_isPrimary ℓ i r x a)).hom.app ν ≫
      (derivedPush (P1.π A) ⋙ Hp _ (2 * ((1 : ℕ) : ℤ))).map ((exactPlusSingleNatIso (shriek (P1.ιU A)) 0).inv.app
        ((Hp _ ((2 * 0 : ℕ) : ℤ)).obj ((lerayShriekAb i r).obj ((CurveTr.Dsh ℓ U ⋙ Sp _ 0).obj ν)))) ≫
      eqToHom (congrArg (fun n ↦ (Hp (SmallEtaleAbelianSheaf (Spec (.of A))) n).obj ((derivedPush (P1.π A)).obj
          ((WeilConjectures.TraceFormula.Additivity.pullPlus (shriek (P1.ιU A))).obj ((Sp _ 0).obj
            ((Hp _ ((2 * 0 : ℕ) : ℤ)).obj ((lerayShriekAb i r).obj ((CurveTr.Dsh ℓ U ⋙ Sp _ 0).obj ν)))))))
        (by norm_num : 2 * ((1 : ℕ) : ℤ) = ((2 * 1 : ℕ) : ℤ))) ≫
      (derivedShriekHigher (P1.ιU A) (P1.π A) ((2 * 1 : ℕ) : ℤ)).map
        ((shriekHigherNatIso i r (2 * 0)).hom.app ((CurveTr.Dsh ℓ U).obj ν)) ≫
      (shriekHigherNatIso (P1.ιU A) (P1.π A) (2 * 1)).hom.app
        ((RfShriek.higher i r (2 * 0)).obj ((CurveTr.Dsh ℓ U).obj ν)) := by sorry

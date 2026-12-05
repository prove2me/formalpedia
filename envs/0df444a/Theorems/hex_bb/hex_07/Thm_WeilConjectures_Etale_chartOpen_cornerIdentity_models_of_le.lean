-- Prove2me | Theorems.hex_bb.hex_07.Thm_WeilConjectures_Etale_chartOpen_cornerIdentity_models_of_le
-- name    : WeilConjectures.Etale.chartOpen_cornerIdentity_models_of_le
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-04T09:02:10.061484+00:00
-- url     : https://prove2.me/theorems/bb07a90e-7a98-500f-b1ff-0f4cb498c64d
-- title:
--   Identity of corners for the restriction of the chart trace to an open subset
-- statement:
--   Identity of corners for the restriction of the chart trace to an open subset $\iota:W\to X$: given compactifications of $X$, $W$ and of the base $Y$ over $S$ (proper, locally projective over a perfect field $K$), finite models $a$ of $u:X\to Y$ and $a_W$ of $u\circ\iota$, with fibre dimension bounds and $\ell$ invertible, the corner of $a_W$ through $(\iota,\mathrm{id})$ and $a$ followed by the trace of $a$ agrees, on each level $\mathbb Z/\ell^{\nu+1}$, with the trace $\sigma_W$ of $a_W$, compatibly with the corners of the compactifications.
-- source:
--   Auxiliary step, of this formalization, in the proof of “Restriction of the chart trace to an open subset, under a bound on fibre dimension”, which follows SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.8, p. 216, and 6.2.3, p. 263; Exp. XVIII, 2.9 b), p. 359. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_5e.hex_94.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexShriekConstructibleHeavy
import Definitions.hex_74.hex_89.Def_WeilConjectures_Etale_CohColimEtaleHeavy2
import Definitions.hex_8d.hex_41.Def_WeilConjectures_Etale_DimClosureHeavy
import Definitions.hex_23.hex_af.Def_WeilConjectures_Etale_EtalePointDataHeavy
import Definitions.hex_b5.hex_ad.Def_WeilConjectures_Etale_GaloisCechHeavy
import Definitions.hex_47.hex_a4.Def_WeilConjectures_Etale_LerayShriekLevelsHeavy
import Definitions.hex_82.hex_ec.Def_WeilConjectures_Etale_RfShriekAbsoluteHeavy
import Definitions.hex_5c.hex_50.Def_WeilConjectures_Etale_RfShriekProjHeavy
import Definitions.hex_b9.hex_c0.Def_WeilConjectures_Etale_RfShriekStalkHeavy
import Definitions.hex_93.hex_ab.Def_WeilConjectures_Etale_StalkBaseChangeSecHeavy1
import Definitions.hex_c3.hex_f6.Def_WeilConjectures_Etale_StalkBaseChangeThmHeavy
import Definitions.hex_9d.hex_e8.Def_WeilConjectures_Etale_TraceFlatLocalSectionsHeavy
import Definitions.hex_6d.hex_78.Def_WeilConjectures_Etale_TraceFlatPieceHeavy2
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
import Definitions.hex_99.hex_b2.Def_WeilConjectures_PoincareDuality_TraceFKChartTopLevelsHeavy1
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
import Theorems.hex_21.hex_1c.Thm_WeilConjectures_PoincareDuality_TraceFK_constantLevelShriek_isPrimary
import Theorems.hex_98.hex_53.Thm_WeilConjectures_PoincareDuality_TraceFK_constantLevelComplex_isLevel
import Definitions.hex_5b.hex_38.Def_WeilConjectures_Etale_OpenCounitConst

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK
local notation "Sp" => DerivedCategory.Plus.singleFunctor
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.chartOpen_cornerIdentity_models_of_le {K : Type} [Field K] [PerfectField K] (ℓ : ℕ) [Fact ℓ.Prime]
    {W X Y S Pc PcW PC : Scheme.{0}} (w : S ⟶ Spec (.of K)) (ι : W ⟶ X) [IsOpenImmersion ι]
    (cj : X ⟶ Pc) [IsOpenImmersion cj] (cp : Pc ⟶ S) [IsProper cp]
    (cWj : W ⟶ PcW) [IsOpenImmersion cWj] (cWp : PcW ⟶ S) [IsProper cWp]
    {u : X ⟶ Y} [Flat u] [LocallyOfFinitePresentation u] (a : Model u) [IsFinite a.p]
    {uW : W ⟶ Y} [Flat uW] [LocallyOfFinitePresentation uW] (aW : Model uW)
    (Cj : Y ⟶ PC) [IsOpenImmersion Cj] (Cp : PC ⟶ S) [IsProper Cp]
    [LocallyOfFiniteType (cp ≫ w)] [LocallyOfFiniteType (cWp ≫ w)] [LocallyOfFiniteType (Cp ≫ w)]
    [TopologicalSpace.NoetherianSpace X] [TopologicalSpace.NoetherianSpace W]
    [IsLocallyNoetherian S] [IsLocallyNoetherian Y]
    (hc : LocallyProjective K cp) (hcW : LocallyProjective K cWp) (ha : LocallyProjective K a.p) (haW : LocallyProjective K aW.p) (hC : LocallyProjective K Cp)
    (hι : LocallyProjective K (𝟙 X))
    (h₁ : cWj ≫ cWp = ((ι ≫ 𝟙 X) ≫ cj) ≫ cp) (h₂ : cj ≫ cp = ((a.j ≫ a.p) ≫ Cj) ≫ Cp)
    (h₃ : cWj ≫ cWp = ((aW.j ≫ aW.p) ≫ Cj) ≫ Cp)
    (h₄ : aW.j ≫ aW.p = ((ι ≫ 𝟙 X) ≫ a.j) ≫ a.p) (d : ℕ)
    (hdc : ∀ s : S, topologicalKrullDim ↥((cj ≫ cp).base ⁻¹' {s}) ≤ (d + 0 : ℕ))
    (hdC : ∀ s : S, topologicalKrullDim ↥((Cj ≫ Cp).base ⁻¹' {s}) ≤ d)
    (hda : ∀ y : Y, topologicalKrullDim ↥((a.j ≫ a.p).base ⁻¹' {y}) ≤ (0 : ℕ))
    (hS : IsUnit (ℓ : Γ(S, ⊤))) (hY : IsUnit (ℓ : Γ(Y, ⊤)))
    [∀ x, ((lerayShriekAb ι (𝟙 X)).obj ((CurveTr.Dsh ℓ W ⋙ Sp _ 0).obj x)).IsLE ((2 * 0 : ℕ) : ℤ)]
    [∀ x, ((lerayShriekAb a.j a.p).obj ((CurveTr.Dsh ℓ X ⋙ Sp _ 0).obj x)).IsLE ((2 * 0 : ℕ) : ℤ)]
    [∀ x, ((lerayShriekAb aW.j aW.p).obj ((CurveTr.Dsh ℓ W ⋙ Sp _ 0).obj x)).IsLE ((2 * 0 : ℕ) : ℤ)]
    (ν : ℕ)
    (σW : (CurveTr.Dsh ℓ W ⋙ RfShriek.higher aW.j aW.p (2 * 0)).obj ν ⟶ (CurveTr.Dsh ℓ Y).obj ν)
    (hσW :
      (lerayShriekCorner (Cj ≫ Cp ≫ w) aW.j aW.p a.j a.p ι (𝟙 X) haW ha hι h₄ 0 0 ℓ hda hY
        (CurveTr.Dsh ℓ W) (constantLevelComplex_isLevel ℓ W)
        (fun x b => constantLevelShriek_isPrimary ℓ ι (𝟙 X) x b)).hom.app ν ≫
        (Functor.associator (CurveTr.Dsh ℓ W) (RfShriek.higher ι (𝟙 X) (2 * 0))
          (RfShriek.higher a.j a.p (2 * 0))).inv.app ν ≫
        (higher a 0).map (X := (CurveTr.Dsh ℓ W ⋙ RfShriek.higher ι (𝟙 X) (2 * 0)).obj ν)
          (Y := (CurveTr.Dsh ℓ X).obj ν) ((openCounitLevels ℓ ι).app ν) ≫
        (((Functor.associator _ _ _).hom ≫ Functor.whiskerLeft (CurveTr.Lseq ℓ) (qfTraceConst a) :
          CurveTr.Dsh ℓ X ⋙ higher a 0 ⟶ CurveTr.Dsh ℓ Y).app ν) = σW) :
    (@id (CurveTr.Dsh ℓ W ⋙ RfShriek.higher cWj cWp (2 * (d + 0)) ≅
          CurveTr.Dsh ℓ W ⋙ RfShriek.higher ι (𝟙 X) (2 * 0) ⋙ RfShriek.higher cj cp (2 * (d + 0)))
        (lerayShriekCorner w cWj cWp cj cp ι (𝟙 X) hcW hc hι h₁ (d + 0) 0 ℓ hdc hS (CurveTr.Dsh ℓ W)
        (constantLevelComplex_isLevel ℓ W) (fun x b => constantLevelShriek_isPrimary ℓ ι (𝟙 X) x b))).hom.app ν ≫
      (Functor.associator (CurveTr.Dsh ℓ W) (RfShriek.higher ι (𝟙 X) (2 * 0))
        (RfShriek.higher cj cp (2 * (d + 0)))).inv.app ν ≫
      (RfShriek.higher cj cp (2 * (d + 0))).map (X := (CurveTr.Dsh ℓ W ⋙ RfShriek.higher ι (𝟙 X) (2 * 0)).obj ν)
        (Y := (CurveTr.Dsh ℓ X).obj ν) ((openCounitLevels ℓ ι).app ν) ≫
      (lerayShriekCorner w cj cp Cj Cp a.j a.p hc hC ha h₂ d 0 ℓ hdC hS (CurveTr.Dsh ℓ X)
        (constantLevelComplex_isLevel ℓ X) (fun x b => constantLevelShriek_isPrimary ℓ a.j a.p x b)).hom.app ν ≫
      (RfShriek.higher Cj Cp (2 * d)).map
        (((Functor.associator _ _ _).hom ≫ Functor.whiskerLeft (CurveTr.Lseq ℓ) (qfTraceConst a) :
          CurveTr.Dsh ℓ X ⋙ higher a 0 ⟶ CurveTr.Dsh ℓ Y).app ν) =
    (@id (CurveTr.Dsh ℓ W ⋙ RfShriek.higher cWj cWp (2 * (d + 0)) ≅
          CurveTr.Dsh ℓ W ⋙ RfShriek.higher aW.j aW.p (2 * 0) ⋙ RfShriek.higher Cj Cp (2 * d))
        (lerayShriekCorner w cWj cWp Cj Cp aW.j aW.p hcW hC haW h₃ d 0 ℓ hdC hS (CurveTr.Dsh ℓ W)
        (constantLevelComplex_isLevel ℓ W)
        (fun x b => constantLevelShriek_isPrimary ℓ aW.j aW.p x b))).hom.app ν ≫
      (RfShriek.higher Cj Cp (2 * d)).map σW := by sorry

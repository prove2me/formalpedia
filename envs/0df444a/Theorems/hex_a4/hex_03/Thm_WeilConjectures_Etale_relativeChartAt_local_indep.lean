-- Prove2me | Theorems.hex_a4.hex_03.Thm_WeilConjectures_Etale_relativeChartAt_local_indep
-- name    : WeilConjectures.Etale.relativeChartAt_local_indep
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-04T23:59:17.459742+00:00
-- url     : https://prove2.me/theorems/a403fcf8-ee5f-5a53-84f9-d38f6d76cd9c
-- title:
--   Local independence of the chart trace from the chart, smooth algebraic case
-- statement:
--   Let $\ell$ be a prime invertible in the algebraically closed field $K$, $B$ a finitely generated $K$-algebra with $\operatorname{Spec}B$ smooth of relative dimension $n+1$, $f,g:K[x_0,\dots,x_n]\to B$ two $K$-algebra maps whose spectra are flat, quasi-finite and of finite presentation (`ChartGood`), and $q$ a closed point of $\operatorname{Spec}B$. Then there is a Noetherian $K$-algebra $B'$ of finite type over $K$ with $\operatorname{Spec}B'\to\operatorname{Spec}B$ an open immersion whose image contains $q$, such that the two composite charts $\operatorname{Spec}B'\to\mathbb A^{n+1}_K$ give the same chart trace: for all models $a_1,a_2$ (finite, locally projective) of the two charts, $C_1,C_2$ of $\mathbb A^{n+1}_K$ and $c$ of $\operatorname{Spec}B'\to\operatorname{Spec}K$ (locally projective),
--   $$\texttt{relativeChartAt}(f',a_1,C_1,c)=\texttt{relativeChartAt}(g',a_2,C_2,c).$$
--   `relativeChartAt ℓ hℓ A d u a C hf c` is the top-degree trace $R^{2d}(c)_!\Lambda_{X,\nu}\to\Lambda_{\operatorname{Spec}A,\nu}$ (a morphism of systems in $\nu$) attached to a quasi-finite flat chart $u:X\to\mathbb A^d_A$ over $f:X\to\operatorname{Spec}A$, computed with a finite model $a$ of $u$, a model $C$ of $\mathbb A^d_A\to\operatorname{Spec}A$ and a model $c$ of $f$, all with locally projective proper parts.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 2.9 b), p. 359, and 2.8.2, p. 359; Freitag–Kiehl, Étale Cohomology and the Weil Conjecture (Springer 1988), Chapter II, 1.10 a), pp. 141–142. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_5e.hex_94.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexShriekConstructibleHeavy
import Definitions.hex_74.hex_89.Def_WeilConjectures_Etale_CohColimEtaleHeavy2
import Definitions.hex_8d.hex_41.Def_WeilConjectures_Etale_DimClosureHeavy
import Definitions.hex_23.hex_af.Def_WeilConjectures_Etale_EtalePointDataHeavy
import Definitions.hex_b5.hex_ad.Def_WeilConjectures_Etale_GaloisCechHeavy
import Definitions.hex_56.hex_f5.Def_WeilConjectures_Etale_RelativeChartAtHeavy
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
import Definitions.hex_eb.hex_48.Def_WeilConjectures_PoincareDuality_TraceFKHigherGlobalSectionGermHeavy
import Definitions.hex_19.hex_c2.Def_WeilConjectures_PoincareDuality_TraceFKProjectiveLineConstFieldChangeHeavy
import Definitions.hex_6a.hex_20.Def_WeilConjectures_PoincareDuality_TraceFKProjectiveLineKummerFibreHeavy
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
import Definitions.hex_69.hex_5d.Def_WeilConjectures_Etale_ChartGood

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality.TraceFK
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.relativeChartAt_local_indep (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) {B : Type} [CommRing B] [Algebra K B] [Algebra.FiniteType K B] (n : ℕ)
    [SmoothOfRelativeDimension (n + 1) (Spec.map (CommRingCat.ofHom (algebraMap K B)))]
    (f g : MvPolynomial (Fin (n + 1)) K →ₐ[K] B) (hf : ChartGood f) (hg : ChartGood g)
    (q : PrimeSpectrum B) (hq : IsClosed ({q} : Set (PrimeSpectrum B))) :
    ∃ (B' : Type) (_ : CommRing B') (_ : Algebra K B') (_ : Algebra B B') (_ : IsScalarTower K B B')
      (_ : IsNoetherianRing B'),
      IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B B'))) ∧
      (∃ q' : PrimeSpectrum B', q'.comap (algebraMap B B') = q) ∧ Algebra.FiniteType K B' ∧
      ∀ (_ : Flat (Spec.map (CommRingCat.ofHom ((IsScalarTower.toAlgHom K B B').comp f).toRingHom))) (_ : LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom ((IsScalarTower.toAlgHom K B B').comp f).toRingHom)))
        (_ : LocallyQuasiFinite (Spec.map (CommRingCat.ofHom ((IsScalarTower.toAlgHom K B B').comp f).toRingHom))) (_ : Flat (Spec.map (CommRingCat.ofHom ((IsScalarTower.toAlgHom K B B').comp g).toRingHom)))
        (_ : LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom ((IsScalarTower.toAlgHom K B B').comp g).toRingHom))) (_ : LocallyQuasiFinite (Spec.map (CommRingCat.ofHom ((IsScalarTower.toAlgHom K B B').comp g).toRingHom)))
        (a₁ : Model (Spec.map (CommRingCat.ofHom ((IsScalarTower.toAlgHom K B B').comp f).toRingHom))) (_ : IsFinite a₁.p) (ha₁ : LocallyProjective K a₁.p)
        (a₂ : Model (Spec.map (CommRingCat.ofHom ((IsScalarTower.toAlgHom K B B').comp g).toRingHom))) (_ : IsFinite a₂.p) (ha₂ : LocallyProjective K a₂.p)
        (C₁ C₂ : Model (Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin (n + 1)) K))))) (hC₁ : LocallyProjective K C₁.p) (hC₂ : LocallyProjective K C₂.p)
        (c : Model (Spec.map (CommRingCat.ofHom (algebraMap K B')))) (hc : LocallyProjective K c.p),
        relativeChartAt ℓ hℓ K (n + 1) (Spec.map (CommRingCat.ofHom ((IsScalarTower.toAlgHom K B B').comp f).toRingHom)) a₁ ha₁ C₁ hC₁
            (by rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; congr 2; exact ((IsScalarTower.toAlgHom K B B').comp f).comp_algebraMap) c hc =
          relativeChartAt ℓ hℓ K (n + 1) (Spec.map (CommRingCat.ofHom ((IsScalarTower.toAlgHom K B B').comp g).toRingHom)) a₂ ha₂ C₂ hC₂
            (by rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; congr 2; exact ((IsScalarTower.toAlgHom K B B').comp g).comp_algebraMap) c hc := by sorry

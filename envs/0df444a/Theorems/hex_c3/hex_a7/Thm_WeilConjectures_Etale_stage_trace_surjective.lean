-- Prove2me | Theorems.hex_c3.hex_a7.Thm_WeilConjectures_Etale_stage_trace_surjective
-- name    : WeilConjectures.Etale.stage_trace_surjective
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-04T04:21:52.958832+00:00
-- url     : https://prove2.me/theorems/c3a70186-8cff-5088-8f33-f844cb01e552
-- title:
--   Surjectivity of the chart trace at a stage, on stalks over the closed point
-- statement:
--   An elementary fibration datum $D$ over a ring $B$ consists of a scheme $X$, a morphism $f:X\to\operatorname{Spec}B$ and a finite morphism $\pi:X\to\mathbb P^1_B$ over $\operatorname{Spec}B$. For a ring map $\varphi:B\to B'$, an open immersion $e:W\to X$ and an étale $j_0:W_0\to W$, write $X_{B'}$, $W_{B'}$, $W_{0,B'}$ for the base changes along $\operatorname{Spec}B'\to\operatorname{Spec}B$, and $R^qf'_!$ for $R^q$ of the proper projection $X_{B'}\to\operatorname{Spec}B'$ composed with extension by zero along $W_{B'}\to X_{B'}$. For an étale $j:V\to U$ and a prime $\ell$, $\Lambda_j=j_!j^*\Lambda$ with $\Lambda=\mathbb Z/\ell^{\nu+1}$; for $g$ étale over $V$, $\Lambda_{j\circ g}\to\Lambda_j$ is the induced map (the counit of $g_!\dashv g^*$). For a geometric point $s:\operatorname{Spec}\Omega\to\operatorname{Spec}B$ ($\Omega$ separably closed), $\mathcal O^{sh}$ is the strict henselization of $B$ at $s$. For a geometric point $s$ of $\operatorname{Spec}B$, $(B_i)_{i\in I_0}$ denotes the rings of a cofinal system of affine étale neighbourhoods of $s$, with $\varphi_i:B\to B_i$ and $\psi_i:B_i\to\mathcal O^{sh}$. $\Lambda_J\cong J_!\Lambda$ denotes the canonical identification of the generator with the extension by zero of the constant sheaf, and $\mathrm{aug}_J:J_!\Lambda\to\Lambda$ the augmentation (counit). $\Lambda=\mathbb Z/\ell^{\nu+1}$ (the level-$\nu$ coefficient group).
--
--   Let $K$ be algebraically closed with $\ell\neq 0$ in $K$, $B$ a finitely generated $K$-algebra, $j_0:W_0\to W$ étale with $W_0$ affine, $w_0\in W_0$ over $s$, $l\in I_0$ with $B_l$ a finitely generated $K$-algebra over $B$, and a chart $(i',t',r',p_\Gamma')$ over $B_l$ with $t'\circ i'$ the inclusion $W_{B_l}\to X_{B_l}$, $\pi\circ p_\Gamma'$ the projection $X_{B_l}\to\operatorname{Spec}B_l$ (proper, locally projective), $i'\circ r'$ étale, and a root $\zeta'\in B_l$; let $T_l$ be the chart trace (with an identification $E$ of the coefficient groups). Then for every affine $V$ with an étale $g:V\to W_{0,B_l}$ and $y\in V$ over $w_0$, and every geometric point $c$ of $\operatorname{Spec}\mathcal O^{sh}$ over the closed point whose image in $\operatorname{Spec}B_l$ is the image of $y$, the map $T_l\circ R^2f_{B_l!}(\mathrm{aug}_{J_l}\circ(\Lambda_{J_l\circ g}\to\Lambda_{J_l}))$ is surjective on stalks at $c$.
-- source:
--   E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter II, §1, reformulation of local acyclicity without henselizations: the image of $H^0$ of geometric fibres, its dual in $H^2_c$, and the trace, pp. 147–148 (PDF pp. 163–164). E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter II, §1, Lemma 1.9 and the trace $S_{X/S}=S_{\mathbb A^d_S/S}\circ S_{X/\mathbb A^d_S}$ attached to an étale chart, pp. 140–141 (PDF pp. 156–157). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_5e.hex_94.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexShriekConstructibleHeavy
import Definitions.hex_9b.hex_c2.Def_WeilConjectures_Etale_ChartTraceZHeavy
import Definitions.hex_74.hex_89.Def_WeilConjectures_Etale_CohColimEtaleHeavy2
import Definitions.hex_8d.hex_41.Def_WeilConjectures_Etale_DimClosureHeavy
import Definitions.hex_23.hex_af.Def_WeilConjectures_Etale_EtalePointDataHeavy
import Definitions.hex_b5.hex_ad.Def_WeilConjectures_Etale_GaloisCechHeavy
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
import Definitions.hex_c3.hex_a4.Def_WeilConjectures_Etale_RSL_RelStepConclusionAt
import Definitions.hex_4f.hex_cd.Def_WeilConjectures_PoincareDuality_TraceFKQfTraceFiniteModelApp

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.FundSucc WeilConjectures.PoincareDuality.TraceFK
open WeilConjectures.P1Proper.ElemFib WeilConjectures.Etale.ShStalk
open WeilConjectures.Etale.TorsionColim (zmodAb)
local notation "𝔸¹[" A "]" => Spec (CommRingCat.of (Polynomial A))
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.stage_trace_surjective (ℓ : ℕ) [Fact ℓ.Prime] (K : Type) [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) {B : Type} [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    (D : ElemFibData B) {W : Scheme.{0}} (e : W ⟶ D.X) [IsOpenImmersion e]
    {W₀ : Scheme.{0}} (j₀ : W₀ ⟶ W) [AlgebraicGeometry.Etale j₀] [IsAffine W₀] (w₀ : W₀)
    {Ω₀ : Type} [Field Ω₀] [IsSepClosed Ω₀] (s : Spec (.of Ω₀) ⟶ Spec (.of B))
    (hws : (j₀ ≫ e ≫ D.f) w₀ = s default) (ν : ℕ) (l : I₀ s)
    [Algebra K ((RSL.Rf s).obj (op l))] [Algebra.FiniteType K ((RSL.Rf s).obj (op l))]
    (hφK : (RSL.phi s l).comp (algebraMap K B) = algebraMap K ((RSL.Rf s).obj (op l)))
    {M' : Scheme.{0}} (i' : bcW D e (RSL.phi s l) ⟶ M') (t' : M' ⟶ bcP D (RSL.phi s l))
    (r' : M' ⟶ 𝔸¹[(RSL.Rf s).obj (op l)]) (pΓ' : bcP D (RSL.phi s l) ⟶ P1 ((RSL.Rf s).obj (op l)))
    [IsOpenImmersion i'] [IsOpenImmersion t'] [IsFinite r'] [IsFinite pΓ']
    [Flat (i' ≫ r')] [LocallyOfFinitePresentation (i' ≫ r')] [LocallyQuasiFinite (i' ≫ r')]
    [AlgebraicGeometry.Etale (i' ≫ r')]
    [Flat ((i' ≫ t') ≫ pΓ')] [LocallyOfFinitePresentation ((i' ≫ t') ≫ pΓ')]
    [TopologicalSpace.NoetherianSpace (bcW D e (RSL.phi s l))]
    [IsProper (pullback.snd D.f (Spec.map (CommRingCat.ofHom (RSL.phi s l))))]
    (hpP : LocallyProjective K pΓ') (hr : LocallyProjective K r')
    (hf' : LocallyProjective K (pullback.snd D.f (Spec.map (CommRingCat.ofHom (RSL.phi s l)))))
    (he : ∀ y : 𝔸¹[(RSL.Rf s).obj (op l)], topologicalKrullDim ↥((i' ≫ r').base ⁻¹' {y}) ≤ 0)
    (hit : i' ≫ t' = bcE D e (RSL.phi s l))
    (hpf : pΓ' ≫ P1.π ((RSL.Rf s).obj (op l)) =
      pullback.snd D.f (Spec.map (CommRingCat.ofHom (RSL.phi s l))))
    (hA : IsPullback t' r' pΓ' (P1.ιU ((RSL.Rf s).obj (op l))))
    (hΓ : (i' ≫ t') ≫ pΓ' = (i' ≫ r') ≫ P1.ιU ((RSL.Rf s).obj (op l)))
    (fac' : bcE D e (RSL.phi s l) ≫ pullback.snd D.f (Spec.map (CommRingCat.ofHom (RSL.phi s l))) =
      (i' ≫ r') ≫ Spec.map (CommRingCat.ofHom
        (Polynomial.C : (RSL.Rf s).obj (op l) →+* Polynomial ((RSL.Rf s).obj (op l)))))
    {ζ' : (RSL.Rf s).obj (op l)} (hζ' : ζ' ^ (ℓ ^ (ν + 1)) = 1)
    (hu' : ∀ k : ℕ, 0 < k → k < ℓ ^ (ν + 1) → IsUnit (ζ' ^ k - 1))
    (E : zmodAb.{0} (ℓ ^ (ν + 1)) ≅ (WeilConjectures.PoincareDuality.CurveTr.Lseq ℓ).obj ν) :
    ∀ {V : Scheme.{0}} [IsAffine V] (g : V ⟶ bcW₀ D e j₀ (RSL.phi s l))
      [AlgebraicGeometry.Etale g] (y : V), pullback.fst j₀ _ (g y) = w₀ →
      ∀ {Ω : Type} [Field Ω] [IsSepClosed Ω] (c : OSh s →+* Ω),
        (∀ r : OSh s, c r = 0 ↔ r ∈ IsLocalRing.maximalIdeal (OSh s)) →
        (g ≫ bcPi D e j₀ (RSL.phi s l)) y =
          (Spec.map (CommRingCat.ofHom (c.comp (RSL.psi s l).hom))) default →
        Function.Surjective ((Scheme.pointSmallEtale
            (Spec.map (CommRingCat.ofHom (c.comp (RSL.psi s l).hom)))).sheafFiber.map
          ((RfShriek.higher (bcE D e (RSL.phi s l)) (pullback.snd D.f (Spec.map (CommRingCat.ofHom (RSL.phi s l)))) 2).map (shriekGenMap ℓ (bcJ₀ D e j₀ (RSL.phi s l)) g ν) ≫
            (RfShriek.higher (bcE D e (RSL.phi s l)) (pullback.snd D.f (Spec.map (CommRingCat.ofHom (RSL.phi s l)))) 2).map ((shriekGenIso ℓ (bcJ₀ D e j₀ (RSL.phi s l)) ν).hom ≫ genHomOf (ℓ ^ (ν + 1)) (termIso (bcJ₀ D e j₀ (RSL.phi s l))).inv ≫
                (genShriekIso (bcJ₀ D e j₀ (RSL.phi s l)) (ℓ ^ (ν + 1)) (termObj (bcW₀ D e j₀ (RSL.phi s l)))).hom ≫
                (shriek (bcJ₀ D e j₀ (RSL.phi s l))).map (genTermIso (bcW₀ D e j₀ (RSL.phi s l)) (ℓ ^ (ν + 1))).hom ≫ etaleAug (bcJ₀ D e j₀ (RSL.phi s l)) (zmodAb (ℓ ^ (ν + 1)))) ≫
            chartTraceZ ℓ K hℓ ((RSL.Rf s).obj (op l)) (i' ≫ r') (openFiniteModel i' r') (bcE D e (RSL.phi s l))
              (pullback.snd D.f (Spec.map (CommRingCat.ofHom (RSL.phi s l)))) fac' hf' ν hζ' hu' E)) := by sorry

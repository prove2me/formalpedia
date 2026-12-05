-- Prove2me | Theorems.hex_93.hex_2a.Thm_WeilConjectures_Etale_stageTrace_stalk_curveTrace
-- name    : WeilConjectures.Etale.stageTrace_stalk_curveTrace
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-04T04:21:55.272821+00:00
-- url     : https://prove2.me/theorems/932a8d13-151b-5786-b823-797992555240
-- title:
--   The chart trace on the stalk trace is the curve trace of the fibre trace
-- statement:
--   $\Lambda=\mathbb Z/\ell^{\nu+1}$ (the level-$\nu$ coefficient group). Let $K$ be algebraically closed with $\ell\neq 0$ in $K$ and $A$ a finitely generated $K$-algebra. A chart over $A$ consists of open immersions $i:X\to M$, $t:M\to P$ with $X$ noetherian, and finite morphisms $r:M\to\mathbb A^1_A$, $p_\Gamma:P\to\mathbb P^1_A$, such that $i\circ r$ is flat and locally of finite presentation and $p_\Gamma\circ t\circ i$ equals $i\circ r$ followed by $\mathbb A^1_A\subset\mathbb P^1_A$; write $\pi_A:\mathbb P^1_A\to\operatorname{Spec}A$. In addition: $t$ is the base change of $\mathbb A^1_A\subset\mathbb P^1_A$ along $p_\Gamma$; $i\circ r$ is locally quasi-finite with fibres of dimension $\le 0$; $p_\Gamma\circ t\circ i$ is flat and locally of finite presentation; $r$, $p_\Gamma$, $\pi_Ap_\Gamma$ and $\pi_A$ are locally projective over $K$; $\pi_Ap_\Gamma$ and $\pi_A$ are locally of finite type over $K$; $A$ and $A[T]$ are noetherian with $\ell$ invertible; the fibres of $\mathbb A^1_A\to\operatorname{Spec}A$ have dimension $\le 1$. For $\zeta\in A$ with $\zeta^{\ell^{\nu+1}}=1$ and $\zeta^k-1$ a unit for $0<k<\ell^{\nu+1}$, the chart trace $\operatorname{Tr}_A:R^2(\pi_Ap_\Gamma)_!\Lambda_X\to\Lambda_{\operatorname{Spec}A}$ (Lean `affineLineChartTrace`, for the compactification $X\xrightarrow{t\circ i}P\xrightarrow{\pi_Ap_\Gamma}\operatorname{Spec}A$ and the finite model $(i,r)$ of $i\circ r$) is the composite of the Leray isomorphism, $R^2$ of the degree-zero trace of $(i,r)$ on constant coefficients, and the trace of the affine line. For an algebraically closed field $\Omega$, an open immersion $j:U\to Q$ and a finite $p:Q\to\mathbb P^1_\Omega$ with $p\circ j$ flat and locally of finite presentation, $n$ invertible in $\Omega$ and $\zeta$ a primitive $n$-th root of unity, the curve trace value of $z\in H^2(Q,j_!\mathbb Z/n)$ (Lean `chartCurveTraceValue`) is the image of $z$ under the trace of the finite model $H^2(Q,j_!\mathbb Z/n)\to H^2(\mathbb P^1_\Omega,\mathbb Z/n)$ followed by $H^2(\mathbb P^1_\Omega,\mathbb Z/n)\cong H^2(\mathbb P^1_\Omega,\mu_n)\cong\mathbb Z/n$ (through $\zeta$ and the degree).
--
--   Let $\rho:A\to\Omega$ with $\Omega$ algebraically closed and $\ell^{\nu+1}$ invertible in $\Omega$, $p':P_\Omega\to\mathbb P^1_\Omega$ finite with $P_\Omega$ cartesian over $p_\Gamma$ and the fibre of $t\circ i$ composed with $p'$ flat and locally of finite presentation, $j:V\to X$ étale, and $e_U$, $e_F$ as in the reading of the stalk trace on the geometric fibre. For every $w$ in the cohomology of the fibre with source coefficients, the stalk at $\operatorname{Spec}\Omega$ of $\operatorname{Tr}_A$ applied to the stalk trace of $e_U^{-1}(w)$ is the constant germ of the curve trace value (for the root $\rho(\zeta)$) of the fibre trace of $w$.
-- source:
--   E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter II, §1, Lemma 1.9 and the trace $S_{X/S}=S_{\mathbb A^d_S/S}\circ S_{X/\mathbb A^d_S}$ attached to an étale chart, pp. 140–141 (PDF pp. 156–157). E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter II, §1, reformulation of local acyclicity without henselizations: the image of $H^0$ of geometric fibres, its dual in $H^2_c$, and the trace, pp. 147–148 (PDF pp. 163–164). E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter I, Theorem 8.7 (1), p. 91 (PDF p. 107). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_5e.hex_94.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexShriekConstructibleHeavy
import Definitions.hex_68.hex_1e.Def_WeilConjectures_Etale_AffineLineChartLerayIsoHeavy3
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
import Definitions.hex_4b.hex_78.Def_WeilConjectures_PoincareDuality_TraceFKChartCurveCoordinateChangeHeavy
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
import Definitions.hex_a1.hex_23.Def_WeilConjectures_CompactTrace_CompactTraceGeometricFiberComparison
import Definitions.hex_4f.hex_cd.Def_WeilConjectures_PoincareDuality_TraceFKQfTraceFiniteModelApp

set_option autoImplicit false
open WeilConjectures WeilConjectures.CurveTrace WeilConjectures.HigherDirectImage
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

open WeilConjectures.HigherDirectImage.Sp (constGerm)
open WeilConjectures.HigherDirectImage.Curve

local notation "𝔸¹[" A "]" => Spec (CommRingCat.of (Polynomial A))
open WeilConjectures.CompactTrace
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.stageTrace_stalk_curveTrace (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K] {A : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    (hℓ : (ℓ : K) ≠ 0) {X : Scheme.{0}} [TopologicalSpace.NoetherianSpace X] {M P : Scheme.{0}}
    (i : X ⟶ M) [IsOpenImmersion i] (t : M ⟶ P) [IsOpenImmersion t]
    (r : M ⟶ 𝔸¹[A]) [IsFinite r] (pΓ : P ⟶ P1 A) [IsFinite pΓ]
    [Flat (i ≫ r)] [LocallyOfFinitePresentation (i ≫ r)] [LocallyQuasiFinite (i ≫ r)]
    [LocallyOfFiniteType ((pΓ ≫ P1.π A) ≫ Spec.map (CommRingCat.ofHom (algebraMap K A)))]
    [LocallyOfFiniteType (P1.π A ≫ Spec.map (CommRingCat.ofHom (algebraMap K A)))]
    [IsLocallyNoetherian (Spec (.of A))] [IsLocallyNoetherian (𝔸¹[A])]
    (hpP : LocallyProjective K pΓ) (hr : LocallyProjective K r) (hc : LocallyProjective K (pΓ ≫ P1.π A)) (hπ : LocallyProjective K (P1.π A))
    (hfac : (i ≫ t) ≫ (pΓ ≫ P1.π A) = ((i ≫ r) ≫ P1.ιU A) ≫ P1.π A)
    (hd : ∀ s' : Spec (.of A), topologicalKrullDim ↥((P1.ιU A ≫ P1.π A).base ⁻¹' {s'}) ≤ 1)
    (he : ∀ y : 𝔸¹[A], topologicalKrullDim ↥((i ≫ r).base ⁻¹' {y}) ≤ 0)
    (hY : IsUnit (ℓ : Γ(𝔸¹[A], ⊤))) (hS : IsUnit (ℓ : Γ(Spec (.of A), ⊤)))
    (hA : IsPullback t r pΓ (P1.ιU A))
    [Flat ((i ≫ t) ≫ pΓ)] [LocallyOfFinitePresentation ((i ≫ t) ≫ pΓ)]
    (hΓ : (i ≫ t) ≫ pΓ = (i ≫ r) ≫ P1.ιU A) {Ω : Type} [Field Ω] [IsAlgClosed Ω] (ρ : A →+* Ω)
    {v : P1 Ω ⟶ P1 A} (hv : IsPullback v (P1.π Ω) (P1.π A) (Spec.map (CommRingCat.ofHom ρ)))
    (p' : pullback (pΓ ≫ P1.π A) (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ)) ⟶ P1 Ω) [IsFinite p']
    (hP : IsPullback (pullback.fst (pΓ ≫ P1.π A) (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ))) p' pΓ v)
    (hp' : p' ≫ P1.π Ω = pullback.snd (pΓ ≫ P1.π A) (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ)))
    [Flat (pullback.snd (i ≫ t) (pullback.fst (pΓ ≫ P1.π A) (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ))) ≫ p')] [LocallyOfFinitePresentation (pullback.snd (i ≫ t) (pullback.fst (pΓ ≫ P1.π A) (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ))) ≫ p')]
    [IsIntegral (P1 Ω)] [IsProper (P1.π Ω)] [SmoothOfRelativeDimension 1 (P1.π Ω)]
    (fac : (i ≫ t) ≫ (pΓ ≫ P1.π A) = (i ≫ r) ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : A →+* Polynomial A)))
    (ν : ℕ) [NeZero (ℓ ^ (ν + 1))] (hmΩ : ((ℓ ^ (ν + 1) : ℕ) : Ω) ≠ 0)
    {ζ : A} (hζ : ζ ^ (ℓ ^ (ν + 1)) = 1) (hu : ∀ k : ℕ, 0 < k → k < ℓ ^ (ν + 1) → IsUnit (ζ ^ k - 1))
    {V : Scheme.{0}} (j : V ⟶ X) [AlgebraicGeometry.Etale j]
    (eU : ToType ((Scheme.pointSmallEtale (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ))).sheafFiber.obj
        ((higherDirectImage (pΓ ≫ P1.π A) 2).obj (sourceCoefficient (i ≫ t) j ((CurveTr.Lseq ℓ).obj ν)))) ≃+
        SmallEtaleCohomology (pullback (pΓ ≫ P1.π A) (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ))) (sourceFiberCoefficient (i ≫ t) j (pullback.fst (pΓ ≫ P1.π A) (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ))) ((CurveTr.Lseq ℓ).obj ν)) 2)
    (eF : ToType ((Scheme.pointSmallEtale (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ))).sheafFiber.obj
        ((higherDirectImage (pΓ ≫ P1.π A) 2).obj (targetCoefficient (i ≫ t) ((CurveTr.Lseq ℓ).obj ν)))) ≃+
        SmallEtaleCohomology (pullback (pΓ ≫ P1.π A) (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ))) (targetFiberCoefficient (i ≫ t) (pullback.fst (pΓ ≫ P1.π A) (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ))) ((CurveTr.Lseq ℓ).obj ν)) 2)
    (heF : ∀ y, cohomologyToStalk (pullback.snd (pΓ ≫ P1.π A) (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ))) 2 _
        (Sheaf.H.map (targetFiberIso (i ≫ t) (pullback.fst (pΓ ≫ P1.π A) (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ))) ((CurveTr.Lseq ℓ).obj ν)).inv 2 (eF y)) =
      stalkBaseChange (pΓ ≫ P1.π A) (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ)) 2 (targetCoefficient (i ≫ t) ((CurveTr.Lseq ℓ).obj ν)) y)
    (htr : ∀ y, eF (stalkTrace (i ≫ t) j (pΓ ≫ P1.π A) (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ)) 2 ((CurveTr.Lseq ℓ).obj ν) y) =
      Sheaf.H.map (fiberTrace (i ≫ t) j (pullback.fst (pΓ ≫ P1.π A) (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ))) ((CurveTr.Lseq ℓ).obj ν)) 2 (eU y))
    (w : SmallEtaleCohomology (pullback (pΓ ≫ P1.π A) (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ))) (sourceFiberCoefficient (i ≫ t) j (pullback.fst (pΓ ≫ P1.π A) (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ))) ((CurveTr.Lseq ℓ).obj ν)) 2) :
    (Scheme.pointSmallEtale (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ))).sheafFiber.map
        (affineLineChartTrace ℓ K hℓ A (i ≫ r) (openFiniteModel i r) ({ P := P, j := i ≫ t, p := pΓ ≫ P1.π A, fac := fac } : Model ((i ≫ r) ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : A →+* Polynomial A)))) hc ν hζ hu)
        (stalkTrace (i ≫ t) j (pΓ ≫ P1.π A) (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ)) 2 ((CurveTr.Lseq ℓ).obj ν) (eU.symm w)) =
      constGerm (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ)) (ZN.{0} (ℓ ^ (ν + 1)))
        ⟨chartCurveTraceValue (pullback.snd (i ≫ t) (pullback.fst (pΓ ≫ P1.π A) (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ)))) p' (P1.π Ω) (ℓ ^ (ν + 1)) hmΩ
          (isPrimitiveRoot_map (ℓ ^ (ν + 1)) hζ hu ρ)
          (Sheaf.H.map (fiberTrace (i ≫ t) j (pullback.fst (pΓ ≫ P1.π A) (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ))) ((CurveTr.Lseq ℓ).obj ν)) 2 w)⟩ := by sorry

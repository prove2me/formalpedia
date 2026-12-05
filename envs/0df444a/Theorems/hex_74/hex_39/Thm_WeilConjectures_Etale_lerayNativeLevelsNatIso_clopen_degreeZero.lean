-- Prove2me | Theorems.hex_74.hex_39.Thm_WeilConjectures_Etale_lerayNativeLevelsNatIso_clopen_degreeZero
-- name    : WeilConjectures.Etale.lerayNativeLevelsNatIso_clopen_degreeZero
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T23:52:28.761762+00:00
-- url     : https://prove2.me/theorems/7439e052-e3b9-5a7b-a771-022413b4229d
-- title:
--   The Leray composition isomorphism in degrees $(0,0)$ for finite models with open and closed sections
-- statement:
--   Let $K$ be perfect and $(j,p)$, $(k,q)$, $(i,r)$ models of $X\to S$, $Y\to S$, $X\to Y$ with $p,q,r$ finite and locally projective over $K$, $j,k,i$ open and closed immersions, and $pj=qkri$; assume fibres of dimension $0$, $\ell$ invertible on $Y$ and $S$, and the boundedness hypothesis. At each level $\nu$, the Leray composition isomorphism $R^0(j,p)_!\Lambda_{X,\nu}\cong R^0(k,q)_!R^0(i,r)_!\Lambda_{X,\nu}$ (`lerayNativeLevelsNatIso`, degrees $(0,0)$), followed by $R^0(k,q)_!(\theta_{i,r})$ and $\theta_{k,q}$, equals $\theta_{j,p}$ followed by transport along $pj=(qk)(ri)$ and the inverse of $(qk\,ri)_*\cong(qk)_*(ri)_*$. Here $\theta_{j,p}:R^0(j,p)_!\cong(pj)_*$.
--
--   **Formalization Note.** The identification $\theta:R^0(j,p)_!\cong(pj)_*$ for a model whose open part is also closed is written `openFiniteModelZeroIso j p n hn` (with $n=0$ given by `hn`), i.e. the library isomorphism `openFiniteModelHigherZeroIso j p` precomposed with an explicit `eqToIso` so that its source is literally `RfShriek.higher j p n`. This changes only the presentation (the kernel checks the statement much faster), not the mathematical content.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.8 (a), p. 216, and 5.1.3, p. 214. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_5e.hex_94.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexShriekConstructibleHeavy
import Definitions.hex_74.hex_89.Def_WeilConjectures_Etale_CohColimEtaleHeavy2
import Definitions.hex_8d.hex_41.Def_WeilConjectures_Etale_DimClosureHeavy
import Definitions.hex_23.hex_af.Def_WeilConjectures_Etale_EtalePointDataHeavy
import Definitions.hex_b5.hex_ad.Def_WeilConjectures_Etale_GaloisCechHeavy
import Definitions.hex_87.hex_2a.Def_WeilConjectures_Etale_OpenFiniteModelZeroIsoHeavy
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

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.lerayNativeLevelsNatIso_clopen_degreeZero {K : Type} [Field K] [PerfectField K]
    {X Y S P Q M : Scheme.{0}} (w : S ⟶ Spec (.of K))
    (j : X ⟶ P) [IsOpenImmersion j] [IsClosedImmersion j] (p : P ⟶ S) [IsFinite p]
    (k : Y ⟶ Q) [IsOpenImmersion k] [IsClosedImmersion k] (q : Q ⟶ S) [IsFinite q]
    (i : X ⟶ M) [IsOpenImmersion i] [IsClosedImmersion i] (r : M ⟶ Y) [IsFinite r]
    [LocallyOfFiniteType (p ≫ w)] [LocallyOfFiniteType (q ≫ w)]
    [TopologicalSpace.NoetherianSpace X] [IsLocallyNoetherian S] [IsLocallyNoetherian Y]
    (hp : LocallyProjective K p) (hq : LocallyProjective K q) (hr : LocallyProjective K r)
    (hrk : LocallyProjective K (r ≫ k)) (hp₀ : LocallyProjective K ((r ≫ k) ≫ q))
    (h : j ≫ p = ((i ≫ r) ≫ k) ≫ q) (ℓ : ℕ) [Fact ℓ.Prime]
    (hd : ∀ s : S, topologicalKrullDim ↥((k ≫ q).base ⁻¹' {s}) ≤ (0 : ℕ))
    (he : ∀ y : Y, topologicalKrullDim ↥((i ≫ r).base ⁻¹' {y}) ≤ (0 : ℕ))
    (hY : IsUnit (ℓ : Γ(Y, ⊤))) (hS : IsUnit (ℓ : Γ(S, ⊤)))
    [∀ x, ((lerayShriekAb i r).obj ((CurveTr.Dsh ℓ X ⋙ DerivedCategory.Plus.singleFunctor _ 0).obj x)).IsLE
      ((2 * 0 : ℕ) : ℤ)] (ν : ℕ) :
    (lerayNativeLevelsNatIso w j p k q i r hp hq hr h 0 0 ℓ hd he hY hS).hom.app ν ≫
      (RfShriek.higher k q (2 * 0)).map
        ((openFiniteModelZeroIso i r (2 * 0) rfl).hom.app ((CurveTr.Dsh ℓ X).obj ν)) ≫
      (openFiniteModelZeroIso k q (2 * 0) rfl).hom.app ((smallEtalePushforward (i ≫ r)).obj ((CurveTr.Dsh ℓ X).obj ν)) =
    (openFiniteModelZeroIso j p (2 * (0 + 0)) rfl).hom.app ((CurveTr.Dsh ℓ X).obj ν) ≫
      eqToHom (congrArg (fun f => (smallEtalePushforward f).obj ((CurveTr.Dsh ℓ X).obj ν))
        (h.trans (Category.assoc (i ≫ r) k q))) ≫
      (smallEtalePushforwardComp (i ≫ r) (k ≫ q)).inv.app ((CurveTr.Dsh ℓ X).obj ν) := by sorry

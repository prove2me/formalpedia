-- Prove2me | Theorems.hex_6d.hex_49.Thm_WeilConjectures_Etale_lerayTwoStepTopRead_shift
-- name    : WeilConjectures.Etale.lerayTwoStepTopRead_shift
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T22:53:29.25855+00:00
-- url     : https://prove2.me/theorems/6d491bf3-f96c-5d9c-953f-f81aa04e9865
-- title:
--   Two-step top reading: from a diagram in degree $n$ to the same diagram in degree zero
-- statement:
--   For locally projective models with a step $(i,r)$ of fibre dimension $0$, the two-step top reading on $G[-n]$ (degrees $n+2d$) equals, through the shifted readings of the steps of $Rp_*j_!^+$, the two-step reading on $G[0]$ (degrees $2d$).
--   `lerayShriekTopReadNatIso j p hp d` is the top-degree edge isomorphism $H^{e+2d}(R(j,p)_!F)\cong R^{2d}p_*\,j_!\,H^e(F)$ for complexes $F$ concentrated in degrees $\le e$ with $\ell$-primary torsion cohomology, when the fibres of $pj$ have dimension $\le d$.
--   A *shift step* for a functor $F$ between derived categories (`ShiftStep F`) is a natural isomorphism $F(K[1])\cong F(K)[1]$; for right derived functors it is `rfShift`, and for a functor commuting with shifts it is `ShiftStep.ofCommShift`. A natural transformation $\tau:F\to G$ is *compatible* with steps $\sigma$, $\sigma'$ (`ShiftStep.Compat`) when $\sigma'\circ\tau_{K[1]}=\tau_K[1]\circ\sigma$ for all $K$ (`CompatAt` at one object). `singleRead σ n m` is the resulting identification $H^{n+m}F(A[-n])\cong H^mF(A[0])$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.8.3, p. 217, and Lemma 5.2.4, pp. 222–223; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 2.7, p. 357, and 2.9 b), p. 359; J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (1.5), pp. 21–22 ($\Delta$-functors, their composition and morphisms). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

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
import Definitions.hex_a0.hex_1b.Def_WeilConjectures_PoincareDuality_TraceFKLerayProjectiveEdgeNatHeavy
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
import Definitions.hex_e3.hex_5b.Def_WeilConjectures_Etale_LerayTwoStepTopReadShiftDefs

attribute [local instance] WeilConjectures.Etale.tzShriekLimits

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Homological
open WeilConjectures.TraceFormula.Additivity (pullPlus LocallyProjective rfShift)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality.TraceFK (lerayShriekAb lerayShriekTopReadNatIso LerayLevelDiagram lerayProjectiveEdgeNatIso)
open private WeilConjectures.PoincareDuality.TraceFK.singleHomology from Definitions.hex_5d.hex_d7.Def_WeilConjectures_PoincareDuality_TraceFKTopEdgeReadbackNat
local notation "sH" => WeilConjectures.PoincareDuality.TraceFK.singleHomology
local notation "Hp" => DerivedCategory.Plus.homologyFunctor
local notation "Sp" => DerivedCategory.Plus.singleFunctor
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.lerayTwoStepTopRead_shift {K : Type} [Field K] [PerfectField K] {X Y S P Q M : Scheme.{0}}
    (w : S ⟶ Spec (.of K))
    (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) [IsProper p]
    (k : Y ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ S) [IsProper q]
    (i : X ⟶ M) [IsOpenImmersion i] (r : M ⟶ Y) [IsProper r]
    [LocallyOfFiniteType (p ≫ w)] [LocallyOfFiniteType (q ≫ w)]
    [TopologicalSpace.NoetherianSpace X] [IsLocallyNoetherian S] [IsLocallyNoetherian Y]
    (hp : LocallyProjective K p) (hq : LocallyProjective K q) (hr : LocallyProjective K r)
    (h : j ≫ p = ((i ≫ r) ≫ k) ≫ q) (d ℓ : ℕ)
    (hd : ∀ s : S, topologicalKrullDim ↥((k ≫ q).base ⁻¹' {s}) ≤ d)
    (he : ∀ y : Y, topologicalKrullDim ↥((i ≫ r).base ⁻¹' {y}) ≤ (0 : ℕ))
    (hY : IsUnit (ℓ : Γ(Y, ⊤))) (hS : IsUnit (ℓ : Γ(S, ⊤))) {D : Type*} [Category* D]
    (G : D ⥤ SmallEtaleAbelianSheaf X) (n : ℕ)
    (hG : ∀ a : ℤ, LerayLevelDiagram (G ⋙ Sp _ a))
    (hB : ∀ (a : ℕ) (x : D), ((lerayShriekAb i r).obj ((G ⋙ Sp _ (a : ℤ)).obj x)).IsLE (a : ℤ))
    [∀ x, ((G ⋙ Sp _ (n : ℤ)).obj x).IsLE (n : ℤ)]
    [∀ x, (((G ⋙ Sp _ (n : ℤ)) ⋙ pullPlus (shriek i)).obj x).IsLE (n : ℤ)]
    [∀ x, ((lerayShriekAb i r).obj ((G ⋙ Sp _ (n : ℤ)).obj x)).IsLE ((n + 2 * 0 : ℕ) : ℤ)]
    [∀ x, ((G ⋙ Sp _ ((0 : ℕ) : ℤ)).obj x).IsLE ((0 : ℕ) : ℤ)]
    [∀ x, (((G ⋙ Sp _ ((0 : ℕ) : ℤ)) ⋙ pullPlus (shriek i)).obj x).IsLE ((0 : ℕ) : ℤ)]
    [∀ x, ((lerayShriekAb i r).obj ((G ⋙ Sp _ ((0 : ℕ) : ℤ)).obj x)).IsLE ((2 * 0 : ℕ) : ℤ)]
    (t₁ : ∀ (x : D) (a : ℤ), ∃ N : ℕ, (ℓ ^ N) • 𝟙 ((Hp _ a).obj ((G ⋙ Sp _ (n : ℤ)).obj x)) = 0)
    (t₂ : ∀ (x : D) (a : ℤ), ∃ N : ℕ,
      (ℓ ^ N) • 𝟙 ((Hp _ a).obj ((lerayShriekAb i r).obj ((G ⋙ Sp _ (n : ℤ)).obj x))) = 0)
    (t₃ : ∀ (x : D) (a : ℤ), ∃ N : ℕ, (ℓ ^ N) • 𝟙 ((Hp _ a).obj ((G ⋙ Sp _ ((0 : ℕ) : ℤ)).obj x)) = 0)
    (t₄ : ∀ (x : D) (a : ℤ), ∃ N : ℕ,
      (ℓ ^ N) • 𝟙 ((Hp _ a).obj ((lerayShriekAb i r).obj ((G ⋙ Sp _ ((0 : ℕ) : ℤ)).obj x))) = 0)
    (x : D) :
    (lerayProjectiveEdgeNatIso w j p k q i r hp hq hr h d (n + 2 * 0) ℓ hd hS (G ⋙ Sp _ (n : ℤ)) (hG _)
        t₂).hom.app x ≫
        (shriek k ⋙ Sp _ 0 ⋙ derivedPush q ⋙ Hp _ (2 * (d : ℤ))).map
          (eqToHom (by push_cast; rfl) ≫
            (lerayShriekTopReadNatIso i r hr 0 ℓ he hY (G ⋙ Sp _ (n : ℤ)) n t₁).hom.app x ≫
            (Hp _ (2 * ((0 : ℕ) : ℤ))).map ((derivedPush r).map ((Sp _ 0).map ((shriek i).map
              ((sH (n : ℤ) : _ ≅ 𝟭 (SmallEtaleAbelianSheaf X)).hom.app (G.obj x)))))) =
      (ShiftStep.singleRead (ShiftStep.comp (ShiftStep.ofCommShift (pullPlus (shriek j)))
          (rfShift (smallEtalePushforward p))) n (2 * d)).hom.app (G.obj x) ≫
        eqToHom (by rw [show ((2 * d : ℕ) : ℤ) = ((2 * 0 : ℕ) : ℤ) + 2 * (d : ℤ) by push_cast; ring]; rfl) ≫
        (lerayProjectiveEdgeNatIso w j p k q i r hp hq hr h d (2 * 0) ℓ hd hS (G ⋙ Sp _ ((0 : ℕ) : ℤ)) (hG _)
          t₄).hom.app x ≫
        (shriek k ⋙ Sp _ 0 ⋙ derivedPush q ⋙ Hp _ (2 * (d : ℤ))).map
          (eqToHom (by push_cast; rfl) ≫
            (lerayShriekTopReadNatIso i r hr 0 ℓ he hY (G ⋙ Sp _ ((0 : ℕ) : ℤ)) 0 t₃).hom.app x ≫
            (Hp _ (2 * ((0 : ℕ) : ℤ))).map ((derivedPush r).map ((Sp _ 0).map ((shriek i).map
              ((sH ((0 : ℕ) : ℤ) : _ ≅ 𝟭 (SmallEtaleAbelianSheaf X)).hom.app (G.obj x)))))) := by sorry

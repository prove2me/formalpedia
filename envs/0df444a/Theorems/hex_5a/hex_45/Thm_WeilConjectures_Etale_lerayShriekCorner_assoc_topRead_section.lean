-- Prove2me | Theorems.hex_5a.hex_45.Thm_WeilConjectures_Etale_lerayShriekCorner_assoc_topRead_section
-- name    : WeilConjectures.Etale.lerayShriekCorner_assoc_topRead_section
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-04T02:57:46.538093+00:00
-- url     : https://prove2.me/theorems/5a451ec5-d3a9-5a76-a068-ddf82b38ed5e
-- title:
--   The top reading of a degree-zero truncated Leray input is a section of the exchange isomorphism
-- statement:
--   In the setting of the associativity of native Leray corners ($X\xrightarrow{u}T\xrightarrow{a}E\xrightarrow{w}S$ with models $(i_1,r_1)$ of $u$, $(i_2,r_2)$ of $a$, $(k,q)$ of $w$ and the composite models, over a perfect field $K$, $\ell$ invertible, fibre dimension bounds $e$ and $d$), let $x$ be an object of the diagram category $D$. On the degree-zero truncation $K_0=H^0(R(i_1,r_1)_!G[0])[0]$ of the Leray input, the top-degree reading $H^{2e}(R(i_2,r_2)_!K_0(x))\cong R^{2e}r_{2*}(i_{2!}H^0(\cdots))$ (after the degree identification $2e=0+2e$ and the single-complex identification), followed by $H^{2e}Rr_{2*}$ of the exchange isomorphism $i_{2!}^+(-[0])\cong(i_{2!}-)[0]$ and the degree identification back, is the identity.
--
--   **Formalization Note.** This is the case `hZ` of the proof of `lerayShriekCorner_assoc`, stated separately to keep each verification job small. The left exactness of $i_{2!}$ (`[PreservesFiniteLimits (shriek i₂)]`) and the $\ell$-power torsion of the cohomology of $K_0$ (`htT`) are hypotheses; the proof of `lerayShriekCorner_assoc` supplies both.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 2.7.2 (associativity of the trace corners); Exp. XVII, 5.1.8, pp. 216–219. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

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
import Definitions.hex_81.hex_f0.Def_WeilConjectures_PoincareDuality_TraceFKLerayTopReadNatHeavy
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
import Definitions.hex_48.hex_79.Def_WeilConjectures_PoincareDuality_TraceFKExactSingleNat
import Definitions.hex_fb.hex_73.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenExchange

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)

open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality.TraceFK (lerayShriekAb LerayLevelDiagram lerayShriekTopReadNatIso exactPlusSingleNatIso)
open private WeilConjectures.PoincareDuality.TraceFK.singleHomology from Definitions.hex_5d.hex_d7.Def_WeilConjectures_PoincareDuality_TraceFKTopEdgeReadbackNat
local notation "sH" => WeilConjectures.PoincareDuality.TraceFK.singleHomology
local notation "Hp" => DerivedCategory.Plus.homologyFunctor
local notation "Sp" => DerivedCategory.Plus.singleFunctor
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.lerayShriekCorner_assoc_topRead_section {K : Type} [Field K] [PerfectField K]
    {X T E S P M₁ Q₁ M₂ Q M₃ : Scheme.{0}} (w : S ⟶ Spec (.of K))
    (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) [IsProper p]
    (i₁ : X ⟶ M₁) [IsOpenImmersion i₁] (r₁ : M₁ ⟶ T) [IsProper r₁]
    (k₁ : T ⟶ Q₁) [IsOpenImmersion k₁] (q₁ : Q₁ ⟶ S) [IsProper q₁]
    (i₂ : T ⟶ M₂) [IsOpenImmersion i₂] [PreservesFiniteLimits (shriek i₂)] (r₂ : M₂ ⟶ E) [IsProper r₂]
    (k : E ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ S) [IsProper q]
    (i₃ : X ⟶ M₃) [IsOpenImmersion i₃] (r₃ : M₃ ⟶ E) [IsProper r₃]
    [LocallyOfFiniteType (p ≫ w)] [LocallyOfFiniteType (q₁ ≫ w)] [LocallyOfFiniteType (q ≫ w)]
    [TopologicalSpace.NoetherianSpace X] [TopologicalSpace.NoetherianSpace T]
    [IsLocallyNoetherian S] [IsLocallyNoetherian E]
    (hp : LocallyProjective K p) (hr₁ : LocallyProjective K r₁) (hq₁ : LocallyProjective K q₁)
    (hr₂ : LocallyProjective K r₂) (hq : LocallyProjective K q) (hr₃ : LocallyProjective K r₃)
    (h₁ : j ≫ p = ((i₁ ≫ r₁) ≫ k₁) ≫ q₁) (h₂ : k₁ ≫ q₁ = ((i₂ ≫ r₂) ≫ k) ≫ q)
    (h₃ : j ≫ p = ((i₃ ≫ r₃) ≫ k) ≫ q) (h₄ : i₃ ≫ r₃ = ((i₁ ≫ r₁) ≫ i₂) ≫ r₂) (d e ℓ : ℕ)
    (hd₁ : ∀ s : S, topologicalKrullDim ↥((k₁ ≫ q₁).base ⁻¹' {s}) ≤ (d + e : ℕ))
    (hd : ∀ s : S, topologicalKrullDim ↥((k ≫ q).base ⁻¹' {s}) ≤ d)
    (he₂ : ∀ s : E, topologicalKrullDim ↥((i₂ ≫ r₂).base ⁻¹' {s}) ≤ e)
    (hS : IsUnit (ℓ : Γ(S, ⊤))) (hE : IsUnit (ℓ : Γ(E, ⊤)))
    {D : Type*} [Category* D] (G : D ⥤ SmallEtaleAbelianSheaf X)
    (hG : LerayLevelDiagram (G ⋙ Sp (SmallEtaleAbelianSheaf X) 0))
    (hG' : LerayLevelDiagram ((G ⋙ RfShriek.higher i₁ r₁ (2 * 0)) ⋙ Sp (SmallEtaleAbelianSheaf T) 0))
    [∀ x, ((lerayShriekAb i₁ r₁).obj ((G ⋙ Sp _ 0).obj x)).IsLE ((2 * 0 : ℕ) : ℤ)]
    [∀ x, ((lerayShriekAb i₂ r₂).obj (((G ⋙ RfShriek.higher i₁ r₁ (2 * 0)) ⋙ Sp _ 0).obj x)).IsLE
      ((2 * e : ℕ) : ℤ)]
    [∀ x, ((lerayShriekAb i₃ r₃).obj ((G ⋙ Sp _ 0).obj x)).IsLE ((2 * e : ℕ) : ℤ)]
    [∀ x, ((lerayShriekAb i₂ r₂).obj ((lerayShriekAb i₁ r₁).obj ((G ⋙ Sp _ 0).obj x))).IsLE
      ((2 * e : ℕ) : ℤ)]
    (htT : ∀ (x : D) (a : ℤ), ∃ N : ℕ, (ℓ ^ N) • 𝟙 ((Hp _ a).obj ((((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁) ⋙ Hp (SmallEtaleAbelianSheaf T) ((0 : ℕ) : ℤ) ⋙ Sp (SmallEtaleAbelianSheaf T) ((0 : ℕ) : ℤ)).obj x)) = 0)
    (ht₂ : ∀ (x : D) (a : ℤ), ∃ N : ℕ, (ℓ ^ N) • 𝟙 ((Hp _ a).obj
      ((lerayShriekAb i₂ r₂).obj (((G ⋙ RfShriek.higher i₁ r₁ (2 * 0)) ⋙ Sp _ 0).obj x))) = 0)
    (ht₃ : ∀ (x : D) (a : ℤ), ∃ N : ℕ, (ℓ ^ N) • 𝟙 ((Hp _ a).obj
      ((lerayShriekAb i₃ r₃).obj ((G ⋙ Sp _ 0).obj x))) = 0)
    (ht₅ : ∀ (x : D) (a : ℤ), ∃ N : ℕ, (ℓ ^ N) • 𝟙 ((Hp _ a).obj
      ((lerayShriekAb i₂ r₂).obj ((lerayShriekAb i₁ r₁).obj ((G ⋙ Sp _ 0).obj x)))) = 0)
    [∀ x, ((((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁) ⋙ Hp (SmallEtaleAbelianSheaf T) ((0 : ℕ) : ℤ) ⋙
      Sp (SmallEtaleAbelianSheaf T) ((0 : ℕ) : ℤ)).obj x).IsLE ((0 : ℕ) : ℤ)] (x : D) :
    (eqToHom (congrArg (fun n ↦ (Hp (SmallEtaleAbelianSheaf E) n).obj ((lerayShriekAb i₂ r₂).obj ((((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁) ⋙ Hp (SmallEtaleAbelianSheaf T) ((0 : ℕ) : ℤ) ⋙ Sp (SmallEtaleAbelianSheaf T) ((0 : ℕ) : ℤ)).obj x)))
          (by push_cast; ring : ((2 * e : ℕ) : ℤ) = ((0 : ℕ) : ℤ) + 2 * (e : ℤ))) ≫
        (lerayShriekTopReadNatIso i₂ r₂ hr₂ e ℓ he₂ hE (((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁) ⋙ Hp (SmallEtaleAbelianSheaf T) ((0 : ℕ) : ℤ) ⋙ Sp (SmallEtaleAbelianSheaf T) ((0 : ℕ) : ℤ)) 0
          htT).hom.app x ≫
        (Hp _ (2 * (e : ℤ))).map ((derivedPush r₂).map ((Sp _ 0).map ((shriek i₂).map
          ((sH ((0 : ℕ) : ℤ) : _ ≅ 𝟭 (SmallEtaleAbelianSheaf T)).hom.app ((Hp _ ((0 : ℕ) : ℤ)).obj (((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁).obj x))))))) ≫
    (derivedPush r₂ ⋙ Hp (SmallEtaleAbelianSheaf E) (2 * (e : ℤ))).map
      ((exactPlusSingleNatIso (shriek i₂) 0).inv.app
        ((Hp (SmallEtaleAbelianSheaf T) ((2 * 0 : ℕ) : ℤ)).obj
          ((lerayShriekAb i₁ r₁).obj ((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0).obj x)))) ≫
    eqToHom (by rfl) = 𝟙 _ := by sorry

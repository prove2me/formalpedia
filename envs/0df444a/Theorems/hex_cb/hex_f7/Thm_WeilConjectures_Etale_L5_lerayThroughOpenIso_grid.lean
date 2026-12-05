-- Prove2me | Theorems.hex_cb.hex_f7.Thm_WeilConjectures_Etale_L5_lerayThroughOpenIso_grid
-- name    : WeilConjectures.Etale.L5.lerayThroughOpenIso_grid
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T15:51:35.642541+00:00
-- url     : https://prove2.me/theorems/cbf73b28-2c70-5a10-8569-af2147504cad
-- title:
--   Pasting of the passage through an open subset along a grid of cartesian squares
-- statement:
--   Given a grid of cartesian squares $\tau t_{12}$ over $v_2t_2$ and $t_{12}$ over $t_2$ (columns $s_1,\pi,\beta$ and $s_2,b$) above an open immersion $k:Y\to M$, with $\pi,\beta,b,\beta b$ proper and locally projective over a perfect field and $v_1:X\to A_1$ open (squares `H₁₂`, `Hτ`, `H₂`, and the pasted squares `Hc`, `Hv`), $q:M\to S$, a Leray level diagram $E$ on $X$ with $E\circ R(v_1,s_1)_!$ also a level diagram, and an object $x$: the passage through the open subset for $(t_{12},\pi s_2,\beta b,k,v_1\tau,q)$ equals, up to transport, the passage for $(\tau t_{12},s_1,\beta,v_2t_2,v_1,bq)$, followed by the passage for $(t_2,s_2,b,k,v_2,q)$ applied to $E\circ R(v_1,s_1)_!$, followed by $R(k,q)_!$ of the inverse of the passage for $(\tau,s_1,\pi,v_2,v_1,s_2)$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.5–5.1.6 (iii) and 5.1.8 (i), pp. 215–219, and 3.3.2, p. 195. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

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
import Definitions.hex_31.hex_10.Def_WeilConjectures_Etale_LerayThroughOpenIsoHeavy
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
import Definitions.hex_05.hex_3e.Def_WeilConjectures_Etale_L5_LerayThroughOpenIsoGridDefs

attribute [local instance] WeilConjectures.Etale.L5.l5ShriekLimits

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.L5
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)

open WeilConjectures.PoincareDuality.TraceFK (lerayShriekAb LerayLevelDiagram)
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

theorem WeilConjectures.Etale.L5.lerayThroughOpenIso_grid {𝕜 : Type} [Field 𝕜] [PerfectField 𝕜]
    {X A₁ A₁₂ T₁ Y₁ A₂ T₂ Y M S : Scheme.{0}} (v₁ : X ⟶ A₁) [IsOpenImmersion v₁]
    (τ : A₁ ⟶ A₁₂) [IsOpenImmersion τ] (t₁₂ : A₁₂ ⟶ T₁) [IsOpenImmersion t₁₂] (s₁ : A₁ ⟶ Y₁)
    (π : A₁₂ ⟶ A₂) [IsProper π] (hπ : LocallyProjective 𝕜 π) (β : T₁ ⟶ T₂) [IsProper β]
    (hβ : LocallyProjective 𝕜 β) (v₂ : Y₁ ⟶ A₂) [IsOpenImmersion v₂] (t₂ : A₂ ⟶ T₂)
    [IsOpenImmersion t₂] (s₂ : A₂ ⟶ Y) (b : T₂ ⟶ M) [IsProper b] (hb : LocallyProjective 𝕜 b)
    (hβb : LocallyProjective 𝕜 (β ≫ b)) (k : Y ⟶ M) [IsOpenImmersion k] (q : M ⟶ S)
    (H₁₂ : IsPullback t₁₂ π β t₂) (Hτ : IsPullback τ s₁ π v₂) (H₂ : IsPullback t₂ s₂ b k)
    (Hc : IsPullback (τ ≫ t₁₂) s₁ β (v₂ ≫ t₂)) (Hv : IsPullback t₁₂ (π ≫ s₂) (β ≫ b) k)
    {D : Type*} [Category* D] (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X))
    (hE : LerayLevelDiagram E) (hE' : LerayLevelDiagram (E ⋙ lerayShriekAb v₁ s₁)) (x : D) :
    (lerayThroughOpenIso t₁₂ (π ≫ s₂) (β ≫ b) hβb k Hv (v₁ ≫ τ) q E hE).hom.app x =
      eqToHom (by rw [shriekAb_congr₂ (Category.assoc v₁ τ t₁₂) (Category.assoc β b q)]) ≫
        (lerayThroughOpenIso (τ ≫ t₁₂) s₁ β hβ (v₂ ≫ t₂) Hc v₁ (b ≫ q) E hE).hom.app x ≫
        (lerayThroughOpenIso t₂ s₂ b hb k H₂ v₂ q (E ⋙ lerayShriekAb v₁ s₁) hE').hom.app x ≫
        (lerayShriekAb k q).map ((lerayThroughOpenIso τ s₁ π hπ v₂ Hτ v₁ s₂ E hE).inv.app x) := by sorry

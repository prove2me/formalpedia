-- Prove2me | Theorems.hex_ae.hex_e4.Thm_WeilConjectures_Homological_lerayProjectiveCompositionNatIso_shiftCompatAt
-- name    : WeilConjectures.Homological.lerayProjectiveCompositionNatIso_shiftCompatAt
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T15:58:53.942448+00:00
-- url     : https://prove2.me/theorems/aee486f9-32de-5f2c-a377-eb675f5fc935
-- title:
--   The Leray composition isomorphism is compatible with the shift step at each object
-- statement:
--   For a diagram $E$ with $E$ and $E[1]$ Leray level diagrams, at each object $x$ the Leray composition isomorphisms for $E[1]$ and for $E$ are compatible (`CompatAt`) with the shift steps of $Rp_*j_!^+$ and of $Rq_*k_!^+Rr_*i_!^+$.
--   `lerayProjectiveCompositionNatIso w j p k q i r` is the Leray composition isomorphism $R(pj)_!\cong R(k,q)_!\circ R(i,r)_!$ on $D^+$ (on a Leray level diagram) for models $(j,p)$ of $X\to S$, $(i,r)$ of $X\to Y$, $(k,q)$ of $Y\to S$ with $pj=qkri$ and locally projective proper parts over a perfect field $K$; `lerayIndependentNatIso` is the change-of-model isomorphism.
--   A *shift step* for a functor $F$ between derived categories (`ShiftStep F`) is a natural isomorphism $F(K[1])\cong F(K)[1]$; for right derived functors it is `rfShift`, and for a functor commuting with shifts it is `ShiftStep.ofCommShift`. A natural transformation $\tau:F\to G$ is *compatible* with steps $\sigma$, $\sigma'$ (`ShiftStep.Compat`) when $\sigma'\circ\tau_{K[1]}=\tau_K[1]\circ\sigma$ for all $K$ (`CompatAt` at one object). `singleRead σ n m` is the resulting identification $H^{n+m}F(A[-n])\cong H^mF(A[0])$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 1.1–1.2, pp. 162–171, and 5.1.2–5.1.8, pp. 214–219; J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (1.5), p. 21, (2.1.1), pp. 38–39, and (2.2.7), pp. 45–46; Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 13.22.1 (tag 015M), p. 74, and Lemma 13.14.16 (tag 05T2), p. 53. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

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
import Definitions.hex_6f.hex_5f.Def_WeilConjectures_PoincareDuality_TraceFKLerayProjectiveCompositionNatHeavy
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
import Definitions.hex_91.hex_33.Def_WeilConjectures_Homological_ShiftStep_ShiftStep

open WeilConjectures
open WeilConjectures.Homological
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective pullPlus rfShift)

open WeilConjectures.PoincareDuality.TraceFK (LerayLevelDiagram lerayProjectiveCompositionNatIso)

set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.PoincareDuality.TraceFK.shriekFiniteLimitsLerayCompNat

theorem WeilConjectures.Homological.lerayProjectiveCompositionNatIso_shiftCompatAt {K : Type} [Field K] [PerfectField K] {X Y S P Q M : Scheme.{0}} (w : S ⟶ Spec (.of K))
    (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) [IsProper p] (k : Y ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ S)
    [IsProper q] (i : X ⟶ M) [IsOpenImmersion i] (r : M ⟶ Y) [IsProper r] [LocallyOfFiniteType (p ≫ w)]
    [LocallyOfFiniteType (q ≫ w)] [TopologicalSpace.NoetherianSpace X] (hp : LocallyProjective K p)
    (hq : LocallyProjective K q) (hr : LocallyProjective K r) (h : j ≫ p = ((i ≫ r) ≫ k) ≫ q) {D : Type*}
    [Category* D] (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) (hE : LerayLevelDiagram E)
    (hE1 : LerayLevelDiagram (E ⋙ shiftFunctor _ (1 : ℤ))) (x : D) :
    ShiftStep.CompatAt (ShiftStep.comp (ShiftStep.ofCommShift (pullPlus (shriek j))) (rfShift (smallEtalePushforward p))) (ShiftStep.comp (ShiftStep.comp (ShiftStep.ofCommShift (pullPlus (shriek i))) (rfShift (smallEtalePushforward r))) (ShiftStep.comp (ShiftStep.ofCommShift (pullPlus (shriek k))) (rfShift (smallEtalePushforward q)))) (E.obj x)
      ((lerayProjectiveCompositionNatIso w j p k q i r hp hq hr h (E ⋙ shiftFunctor _ (1 : ℤ)) hE1).hom.app x)
      ((lerayProjectiveCompositionNatIso w j p k q i r hp hq hr h E hE).hom.app x) := by sorry

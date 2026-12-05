-- Prove2me | Theorems.hex_54.hex_b3.Thm_WeilConjectures_Etale_nativeReading_fibre_tail_read
-- name    : WeilConjectures.Etale.nativeReading_fibre_tail_read
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T22:05:08.775463+00:00
-- url     : https://prove2.me/theorems/54b34fd3-6565-511c-b84c-5a2ca7644b8e
-- title:
--   Fibre reading of the tail for the native chart reading
-- statement:
--   Over a finitely generated algebra $A$ over an algebraically closed $K$ (with $\ell$ invertible), for a line chart with open immersions $i,t$ and finite $r,p_\Gamma$, the fibre reading of $R^2\pi_*(\varphi)$ followed by the trace of the affine line equals the trace of the line applied to the fibre class of the compact transfer of the coefficient-changed class $z$.
-- source:
--   Auxiliary step, of this formalization, in the proof of “The native chart trace on a fibre class reads through the transfer with supports”, which follows E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter II, §1, Lemma 1.9 and the trace $S_{X/S}=S_{\mathbb A^d_S/S}\circ S_{X/\mathbb A^d_S}$ attached to an étale chart, pp. 140–141 (PDF pp. 156–157). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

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
import Definitions.hex_8a.hex_3b.Def_WeilConjectures_CurveTrace_Nonreduced_CompactTransferHeavy
import Definitions.hex_9c.hex_a6.Def_WeilConjectures_Etale_AbsoluteIntegralClosureKillingHeavy1
import Definitions.hex_24.hex_19.Def_WeilConjectures_Etale_CohColimEtaleHeavy1
import Definitions.hex_4c.hex_01.Def_WeilConjectures_Etale_ConstructibleGeneratorsHeavy
import Definitions.hex_23.hex_af.Def_WeilConjectures_Etale_EtalePointDataHeavy
import Definitions.hex_55.hex_f3.Def_WeilConjectures_Etale_FiniteApproximationEmbeddingHeavy3
import Definitions.hex_ed.hex_85.Def_WeilConjectures_Etale_FiniteBaseChangeHeavy
import Definitions.hex_eb.hex_3e.Def_WeilConjectures_Etale_FiniteEtaleSplittingHeavy1
import Definitions.hex_66.hex_3c.Def_WeilConjectures_Etale_FinitePushforwardEmbeddingHeavy1
import Definitions.hex_64.hex_00.Def_WeilConjectures_Etale_FiniteStrataStratificationHeavy1
import Definitions.hex_b5.hex_ad.Def_WeilConjectures_Etale_GaloisCechHeavy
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
import Definitions.hex_9d.hex_e8.Def_WeilConjectures_Etale_TraceFlatLocalSectionsHeavy
import Definitions.hex_6d.hex_78.Def_WeilConjectures_Etale_TraceFlatPieceHeavy2
import Definitions.hex_99.hex_1c.Def_WeilConjectures_GaloisCohomology_AmitsurComplexHeavy
import Definitions.hex_15.hex_85.Def_WeilConjectures_GaloisCohomology_InflationHeavy
import Definitions.hex_2e.hex_3f.Def_WeilConjectures_HigherDirectImage_CurveDivMVHeavy10
import Mathlib
import Definitions.hex_57.hex_28.Def_WeilConjectures_HigherDirectImage_CurveH2GenHeavy
import Definitions.hex_ef.hex_21.Def_WeilConjectures_HigherDirectImage_CurveRadIntHeavy
import Definitions.hex_46.hex_d8.Def_WeilConjectures_HigherDirectImage_CurveSecBCHeavy4
import Definitions.hex_3a.hex_39.Def_WeilConjectures_P1Proper_ApproxE6StrictHeavy1
import Definitions.hex_34.hex_94.Def_WeilConjectures_P1Proper_AssemblyVanishHeavy
import Definitions.hex_10.hex_d8.Def_WeilConjectures_P1Proper_EtalenessModuloPowers1
import Definitions.hex_e7.hex_25.Def_WeilConjectures_P1Proper_EtalenessModuloPowers2
import Definitions.hex_c0.hex_30.Def_WeilConjectures_P1Proper_LimitDescentGlobalHeavy
import Definitions.hex_a4.hex_b5.Def_WeilConjectures_P1Proper_StalkClosedHeavy1
import Definitions.hex_52.hex_88.Def_WeilConjectures_P1Proper_StrictDescentAllHeavy3
import Definitions.hex_ef.hex_8f.Def_WeilConjectures_P1Proper_StrictDescentHeavy2
import Definitions.hex_0c.hex_95.Def_WeilConjectures_P1Proper_StrictDescentLevelHeavy2
import Definitions.hex_33.hex_e2.Def_WeilConjectures_P1Proper_TensorBaseChangeLimitHeavy1
import Definitions.hex_71.hex_eb.Def_WeilConjectures_P1Proper_TensorBaseChangeLimitHeavy2
import Definitions.hex_ea.hex_33.Def_WeilConjectures_P1Proper_TorsorClassHeavy2
import Definitions.hex_4b.hex_87.Def_WeilConjectures_PoincareDuality_TraceFKAffineLineTopLevelsHeavy2
import Definitions.hex_eb.hex_48.Def_WeilConjectures_PoincareDuality_TraceFKHigherGlobalSectionGermHeavy
import Definitions.hex_19.hex_c2.Def_WeilConjectures_PoincareDuality_TraceFKProjectiveLineConstFieldChangeHeavy
import Definitions.hex_6a.hex_20.Def_WeilConjectures_PoincareDuality_TraceFKProjectiveLineKummerFibreHeavy
import Definitions.hex_1e.hex_a4.Def_WeilConjectures_TraceFormula_FinitenessNoethClosedBCHeavy1
import Definitions.hex_94.hex_38.Def_WeilConjectures_CurveTrace_Nonreduced_HigherFibreClass

open WeilConjectures WeilConjectures.CurveTrace
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK
open WeilConjectures.Etale.TraceFlat (supportedTrace)
open WeilConjectures.CurveTrace.Nonreduced
local notation "𝔸¹[" A "]" => Spec (CommRingCat.of (Polynomial A))
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.nativeReading_fibre_tail_read (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K] {A : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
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
    (hΓ : (i ≫ t) ≫ pΓ = (i ≫ r) ≫ P1.ιU A) {Ω : Type} [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of A)) (ν : ℕ) (z : (compactH (i ≫ t) 2).obj ((CurveTr.Dsh ℓ X).obj ν)) :
    (Scheme.pointSmallEtale s).sheafFiber.map
        ((higherDirectImage (P1.π A) (2 * 1)).map (@id ((shriek (i ≫ t) ⋙ smallEtalePushforward pΓ).obj ((CurveTr.Dsh ℓ X).obj ν) ⟶
            (𝟭 _).obj ((shriek (P1.ιU A)).obj ((CurveTr.Dsh ℓ (𝔸¹[A])).obj ν))) ((smallEtalePushforward pΓ).map ((shriek (i ≫ t)).map
            (chartCoeff (i ≫ r) (P1.ιU A) (i ≫ t) pΓ hΓ ((CurveTr.Lseq ℓ).obj ν))) ≫
          (supportedTrace (i ≫ t) pΓ).app
            ((shriek (P1.ιU A)).obj (const (𝔸¹[A]) ((CurveTr.Lseq ℓ).obj ν))))) ≫ (affineLineTop ℓ hℓ A).hom.app ν)
        (higherFibreClass (P1.π A) s 2 _ ((HFiniteEquiv pΓ ((shriek (i ≫ t)).obj ((CurveTr.Dsh ℓ X).obj ν)) 2).symm z)) =
      (Scheme.pointSmallEtale s).sheafFiber.map
        ((affineLineTop ℓ hℓ A).hom.app ν)
        (higherFibreClass (P1.π A) s 2 _
          (compactTransfer (i ≫ t) pΓ
            ((shriek (P1.ιU A)).obj ((CurveTr.Dsh ℓ (𝔸¹[A])).obj ν))
            ((compactH (i ≫ t) 2).map
              (chartCoeff (i ≫ r) (P1.ιU A) (i ≫ t) pΓ hΓ ((CurveTr.Lseq ℓ).obj ν)) z))) := by sorry

-- Prove2me | Theorems.hex_6a.hex_a3.Thm_GlobalTheory_CMSharedCompare_typings_agree
-- name    : GlobalTheory.CMSharedCompare.typings_agree
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T21:06:59.246981+00:00
-- url     : https://prove2.me/theorems/6aa3f7d5-58b7-5458-9ccd-f00f8435e8fb
-- title:
--   CMShared Compare: typings agree
-- statement:
--   The CMShared Compare construction uses the typings agree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/IsAbelianSchemeOfIsPrincipal.lean#L582-L607
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/IsAbelianSchemeOfIsPrincipal.lean#L582-L607

import Mathlib
import Definitions.hex_24.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsDiffOf
import Definitions.hex_92.hex_73.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_EigenLatticeFibres
import Definitions.hex_fc.hex_56.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IntegralTangentVectorCoordinates
import Definitions.hex_75.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieLatticeLocalBasisDescription
import Definitions.hex_0f.hex_60.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieLatticeFgAndSpanEqTopRingOfIntegers
import Definitions.hex_a0.hex_36.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsUniqueDifferentialMonHomLieBasis
import Definitions.hex_cf.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieAlgebraEigenDecompositionCMSignature
import Definitions.hex_95.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HermitianMetricDifferentialEqOfPairingRelation
import Definitions.hex_ad.hex_15.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmCurveBaseChangeComp
import Definitions.hex_67.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsOfCmTriplePullback
import Definitions.hex_6c.hex_77.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmTensorSmoothOfRelativeDimension
import Definitions.hex_9e.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsInverseIsogenySumOfCmHoms
import Definitions.hex_38.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsogenyOfSurjectivePolAV
import Definitions.hex_d1.hex_af.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_AbelianSchemeSurjectiveOfOntoComplexPoints
import Definitions.hex_d0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CubeLBPairingIsoIffWeilPairingCompatibleOverRing
import Definitions.hex_ac.hex_45.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CommutatorPairingsEqOfCubeLBPairingIso
import Definitions.hex_10.hex_10.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsRigTransport
import Definitions.hex_1f.hex_34.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FlatOfIsFiniteOfFlatGeometricFibres
import Definitions.hex_ff.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_MulAFiniteFlatSurjectiveEtale
import Definitions.hex_c0.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditionalStatement
import Definitions.hex_0f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaUniformisationComplexAbelianVariety
import Definitions.hex_8b.hex_79.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SemiAbelianHomExtensionDvr
import Definitions.hex_bd.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ConnectedSpaceSpecOfIsLocalRing
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_6f.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsAbelianSchemeOfIsPrincipal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory.CM GlobalTheory.IndefiniteRowSideFullHecke
noncomputable section
open GlobalTheory GlobalTheory.CMSharedCompare
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {K : Type} [Field K] [NumberField K]
variable {T T' : PAT H (Sp (𝓞 K))}

theorem GlobalTheory.CMSharedCompare.typings_agree (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (K : Type) [Field K]
    [NumberField K] :
    (∀ T : PAT H (Sp (𝓞 K)),
      (∀ F : GenFib T.pol, Nonempty (Partner F)) ∧
      (∀ G : EigenLatticeFibres.GenFib T.t, ∃ (F : GenFib T.pol) (Q : Partner F), Q.fib = G) ∧
      ∀ (F : GenFib T.pol) (Q : Partner F),
        (∀ u c, F.IsCoord u c ↔
          IsTangent u ∧ Q.fib.IsVec c (spMap (Chart.dualMapR (algebraMap (𝓞 K) K)) ≫ u.left)) ∧
        F.lieLat = Q.fib.lieLat ∧
        (∀ τ : E →+* K, F.eigLat T.t.act (RingOfIntegers.mapRingHom τ) = Q.fib.eigenLat τ) ∧
        (∀ h, F.IsHerm h ↔ Q.fib.IsPiH h) ∧
        ∀ (T' : PAT H (Sp (𝓞 K))) (F' : GenFib T'.pol) (Q' : Partner F') (f : T.t.G ⟶ T'.t.G) M,
          F.IsDiffOf F' f M ↔ Q.fib.IsDiff Q'.fib f M) ∧
    (∀ t : SAB H (Sp (𝓞 K)), CMCurveHermitianForms.IsPrincipal t ↔ ∃ T : PAT H (Sp (𝓞 K)), T.t = t) ∧
    Function.Bijective (RingOfIntegers.mapRingHom : (E →+* K) → (𝓞 E →+* 𝓞 K)) ∧
    (Splits E K ↔ EigenLatticeFibres.SplitsE E K) ∧
    ∀ (ρ : 𝓞 K) (σ₁ : K →+* ℂ) (p q : ℕ),
      ∃ e : CMObj H K ρ σ₁ p q ≃ {_Y : EigenLatticeFibres.CMObj H K ρ p q // EigenLatticeFibres.SplitsE E K}, ∀ X,
        (e X).1.A = (X.A true).t ∧ (e X).1.A' = (X.A false).t ∧ (e X).1.B = X.B.t ∧
        (∀ i, HEq ((e X).1.ph i) (X.φ (Sum.inl i)) ∧ (e X).1.h i = X.hh (Sum.inl i)) ∧
        ∀ j, HEq ((e X).1.ph' j) (X.φ (Sum.inr j)) ∧ (e X).1.h' j = X.hh (Sum.inr j) := by sorry

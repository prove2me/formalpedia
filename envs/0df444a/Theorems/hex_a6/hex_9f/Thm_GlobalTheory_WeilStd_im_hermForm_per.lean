-- Prove2me | Theorems.hex_a6.hex_9f.Thm_GlobalTheory_WeilStd_im_hermForm_per
-- name    : GlobalTheory.WeilStd.im_hermForm_per
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:27:34.083658+00:00
-- url     : https://prove2.me/theorems/a69ffe73-6d31-5844-95d9-167f554fb98c
-- title:
--   Weil Std: im herm Form per
-- statement:
--   The Weil Std construction uses the im herm Form per property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ImHermFormPer.lean#L35-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ImHermFormPer.lean#L35-L114

import Mathlib
import Definitions.hex_b3.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PushInvertibleModelOfIso
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_d4.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SiegelFamilyNearbyPeriodsSameComponent
import Definitions.hex_ff.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsSiegelFamilyOverNumberField
import Definitions.hex_af.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ContinuousOnThetaFrameValueHolomorphicFamily
import Definitions.hex_d5.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_MemNonzeroLocusPullOn
import Definitions.hex_a5.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_MemNonzeroLocusOfUnit
import Definitions.hex_79.hex_93.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_NotInjOnOfFderivEqZero
import Definitions.hex_71.hex_24.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ThetaFrameValueIndependentNormalForm
import Definitions.hex_be.hex_43.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsThetaFnAndNeZeroOfIsFn
import Definitions.hex_2f.hex_26.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_EntireEqZeroOrEqZeroOfMulEqZero
import Definitions.hex_d5.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ThetaLawSymplecticNormalForm
import Definitions.hex_e7.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_EqZeroOfSemicharacterMultiplier
import Definitions.hex_5c.hex_51.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsEqCexpQuadraticOfEquivalentFactors
import Definitions.hex_d9.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermFormPeriodsAlternatingNondegRankEqTwoMul
import Definitions.hex_0f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaUniformisationComplexAbelianVariety
import Definitions.hex_72.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsLinearOfIsMonHom
import Definitions.hex_8c.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ImHermFormPer
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_7e.hex_56.Thm_GlobalTheory_PairingLevels_Rep_theta
import Theorems.hex_4f.hex_9e.Thm_GlobalTheory_SharpObj_im_hermForm_per
import Theorems.hex_2b.hex_a4.Thm_GlobalTheory_ZJ_TestNorm_IsLift_theta

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.KeyPow GlobalTheory.KeyFam GlobalTheory.ZM GlobalTheory.AbLaw GlobalTheory.KeyCl GlobalTheory.LocM
open Filter Topology Matrix
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.WeilStd
open ReciprocityTheory.PTheta Matrix

theorem GlobalTheory.WeilStd.im_hermForm_per {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ SiegelH (Fin g))
    (k k' : Fin g → ℤ) {Hm : Matrix (Fin g) (Fin g) ℂ} (hH : Hm.IsHermitian)
    (F : (Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ)) (ρ : (Fin g → ℂ) → ℂ) (hρd : Differentiable ℂ ρ) (hρ0 : ∀ z, ρ z ≠ 0)
    (χ : (Fin g ⊕ Fin g → ℤ) → ℂ) (hχ : ∀ r, χ r ≠ 0)
    (h : ∀ r z, ρ (z + per τ r) * (χ r * Complex.exp (Real.pi * hermForm Hm (F z) (F (per τ r)) +
        Real.pi / 2 * hermForm Hm (F (per τ r)) (F (per τ r)))) * theta (Key.halfVec k) (Key.halfVec k') z τ =
      ρ z * theta (Key.halfVec k) (Key.halfVec k') (z + per τ r) τ)
    (p q : Fin g ⊕ Fin g → ℤ) :
    (hermForm Hm (F (per τ p)) (F (per τ q))).im = omegaStd p q := by sorry

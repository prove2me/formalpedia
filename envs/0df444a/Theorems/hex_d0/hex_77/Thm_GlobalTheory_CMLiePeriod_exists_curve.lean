-- Prove2me | Theorems.hex_d0.hex_77.Thm_GlobalTheory_CMLiePeriod_exists_curve
-- name    : GlobalTheory.CMLiePeriod.exists_curve
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T11:01:12.255654+00:00
-- url     : https://prove2.me/theorems/d077669b-e0fa-555c-9bbb-798c7ad041a4
-- title:
--   CMLie Period: exists curve
-- statement:
--   The CMLie Period construction uses the exists curve property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmPeriodRatioAlgebraic.lean#L314-L357
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmPeriodRatioAlgebraic.lean#L314-L357

import Mathlib
import Definitions.hex_32.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PeriodComparison_70ce16d2ffafd38f
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_f4.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowEqOneOfSurjective
import Definitions.hex_ad.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HomDerivDescendsToNumberField
import Definitions.hex_2e.hex_43.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_MultiplierIffExistsHom
import Definitions.hex_72.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDenominatorOfAdelicLattice
import Definitions.hex_aa.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FractionalIdealNormPowSixMulDiscriminantClassInv
import Definitions.hex_be.hex_97.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_PolCountableAndTangentExt
import Definitions.hex_fa.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPolarisedAbelianSchemeLieBasisInvariants
import Definitions.hex_d3.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsCmCurvesOfWeierstrassCurves
import Definitions.hex_85.hex_43.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsDiffSumSmulOfIsLieComb
import Definitions.hex_65.hex_99.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsWithoutCohomology
import Definitions.hex_80.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmPeriodRatioAlgebraic
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.LatVal GlobalTheory.LatJet
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.RealMult GlobalTheory.CMVal
open scoped CategoryTheory.Obj TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CMLiePeriod

theorem GlobalTheory.CMLiePeriod.exists_curve (K : Type) [Field K] [NumberField K] (io : K →+* ℂ) (h2 : Module.finrank ℚ K = 2)
    (hio : ¬ ComplexEmbedding.IsReal io) (Λ₀ : PeriodPair) (Ω₀ : ℂ) (hΛ₀ : GlobalTheory.IndefiniteRowSideFullHecke.LatticeNormTransport.IsLatOf io 1 Λ₀)
    (hΩ : Ω₀ ^ 12 = latDisc Λ₀) :
    ∃ (P₀ : Out.PolAV (Sp Qb)) (t₀ : epsR Qb ⟶ P₀.A) (P : Out.PolAV (Sp ℂ)) (ψ : P.A.left ⟶ P₀.A.left) (t : epsR ℂ ⟶ P.A)
      (w : HolUnif P.A P.L P.g) (Hm : Matrix (Fin P.g) (Fin P.g) ℂ) (χ : w.Λ → ℂ) (ev : (Fin P.g → ℂ) →ₗ[ℂ] ℂ)
      (x : Fin P.g → ℂ) (c : ℂ), IsTangent t₀ ∧ IsGrpPullback P.A P₀.A (spMap (algebraMap Qb ℂ)) ψ ∧
      IsVecOver (algebraMap Qb ℂ) ψ t₀ t ∧ w.IsAH Hm χ ∧ (∀ (k : ℕ) θ, w.IsThetaFn Hm χ k θ → ∃ s, w.IsFnPow k s θ) ∧
      w.IsDiff x t ∧ ev x = 1 ∧ (∀ l ∈ w.Λ, ∃ a : 𝓞 K, ev l = c * io a) ∧ c ≠ 0 ∧ IsAlgebraic ℚ (Ω₀ / c) := by sorry

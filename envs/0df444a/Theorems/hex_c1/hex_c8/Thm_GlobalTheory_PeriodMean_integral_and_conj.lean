-- Prove2me | Theorems.hex_c1.hex_c8.Thm_GlobalTheory_PeriodMean_integral_and_conj
-- name    : GlobalTheory.PeriodMean.integral_and_conj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T06:32:19.685619+00:00
-- url     : https://prove2.me/theorems/c1c8cfed-00a7-5a7b-a270-13b793deae42
-- title:
--   Period Mean: integral and conj
-- statement:
--   The Period Mean construction uses the integral and conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MeanLogPeriodConjugatesEqChowlaSelberg.lean#L23-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MeanLogPeriodConjugatesEqChowlaSelberg.lean#L23-L44

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Definitions.hex_90.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeInvariantsPeriodPairDictionaryStatement
import Definitions.hex_ff.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_MeanLogLieNormSqEqMeanLogEta
import Definitions.hex_95.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsNumberFieldDefiningCmCurveHoms
import Definitions.hex_d3.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsCmCurvesOfWeierstrassCurves
import Definitions.hex_42.hex_40.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsEllipticCurvePolarisedLatticeFamilyStatement
import Definitions.hex_62.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaUniformisationComplexAbelianVarietyStatement
import Definitions.hex_c0.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditionalStatement
import Definitions.hex_13.hex_47.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SemiAbelianHomExtensionDvrStatement
import Definitions.hex_1b.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_Rationality_QCoreGlobPf
import Definitions.hex_e0.hex_07.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeanLogPeriodConjugatesEqChowlaSelberg
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PeriodMean
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CommonField
open scoped UpperHalfPlane nonZeroDivisors

theorem GlobalTheory.PeriodMean.integral_and_conj {k N : IntermediateField ℚ ℂ} [NumberField k] [NumberField N]
    {P Q : Out.PolAV (Sp (𝓞 k))} {v : epsR (𝓞 k) ⟶ P.A} {t : epsR (𝓞 k) ⟶ Q.A}
    {L L' : (𝓞 k →+* ℂ) → PeriodPair} (hP : Curve P v L) (hQ : Curve Q t L') (hk : k ≤ N) {a : N}
    (h : DefinedOver (algebraMap (𝓞 k) k) P v Q t N a) :
    IsIntegral ℤ a ∧ ∀ s : N →+* ℂ,
      ∀ z ∈ (L (s.comp ((IntermediateField.inclusion hk).toRingHom.comp (algebraMap (𝓞 k) k)))).lattice,
        s a * z ∈ (L' (s.comp ((IntermediateField.inclusion hk).toRingHom.comp (algebraMap (𝓞 k) k)))).lattice := by sorry

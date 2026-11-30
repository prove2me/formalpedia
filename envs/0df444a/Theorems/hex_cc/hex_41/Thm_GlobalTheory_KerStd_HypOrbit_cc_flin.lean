-- Prove2me | Theorems.hex_cc.hex_41.Thm_GlobalTheory_KerStd_HypOrbit_cc_flin
-- name    : GlobalTheory.KerStd.HypOrbit.cc_flin
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:18:14.79923+00:00
-- url     : https://prove2.me/theorems/cc4181de-3c1d-59ad-8baa-0185767e9e8e
-- title:
--   Hyp Orbit: cc flin
-- statement:
--   The Hyp Orbit construction uses the cc flin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HyperbolicPairAdditiveCoordsLinearForms.lean#L40-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HyperbolicPairAdditiveCoordsLinearForms.lean#L40-L48

import Definitions.hex_ec.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_StdBases
import Definitions.hex_82.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BeData
import Definitions.hex_ee.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsConstantCoeffOne
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_91.hex_e7.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_KappaIntegralOfCalculation
import Definitions.hex_0b.hex_9b.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_OfClosedInt
import Definitions.hex_49.hex_60.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_BiextensionHypothesesOfLevelOne
import Definitions.hex_78.hex_6d.Def_Formalism_GaussJetBounds_GaussJetProofs_LogarithmWeightComparison
import Definitions.hex_52.hex_e2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitPowerSeriesCoefficients_OrbEmb
import Definitions.hex_86.hex_84.Def_Formalism_GaussJetBounds_GaussJetProofs_OrbMul
import Definitions.hex_5e.hex_27.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetDegreeBound_JetTdegEqDegree
import Definitions.hex_10.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIntegralOrbitSeries
import Definitions.hex_06.hex_28.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StandardSeriesBConditionsLargePrime
import Definitions.hex_74.hex_87.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HyperbolicPairAdditiveCoordsLinearForms
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_32.hex_05.Thm_PI_OrbShared_Tri_IsTri_constantCoeff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric GlobalTheory.KerStd Classical
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.Th1.D (F1 F2 OwOK TrDual phFF)
open Formalism.InvariantFactorPaths.G7 (UnrOK IsLawOfLog cob)
open MvPowerSeries
open Formalism.DworkPowerSeriesWeights (Integral mvExp entLog ZV)
noncomputable section
open GlobalTheory GlobalTheory.KerStd GlobalTheory.KerStd.HypOrbit
open Formalism.InvariantFactorPaths.G7 (lgF at1)

theorem GlobalTheory.KerStd.HypOrbit.cc_flin {p : ℕ} [Fact p.Prime] (hl : 2 ≤ p) {τ m : Type} [Fintype m] (c : m → ℂ_[p]) (v : m → MvPowerSeries τ ℂ_[p])
    (hv : ∀ k, constantCoeff (v k) = 0) :
    constantCoeff (Formalism.L2.Th1.C.flin (lgF ℂ_[p] p) (Formalism.L2.Th1.D.expF ℂ_[p] p) c v) = 0 := by sorry

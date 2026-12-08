-- Prove2me | Theorems.hex_5a.hex_f2.Thm_GlobalTheory_T_theta_integral_le_fundamental_set
-- name    : GlobalTheory.T.theta_integral_le_fundamental_set
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T01:43:26.000421+00:00
-- url     : https://prove2.me/theorems/5af23dd2-2561-507e-a8ba-75b21924f646
-- title:
--   T: theta integral le fundamental set
-- statement:
--   The T construction uses the theta integral le fundamental set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThetaIntegralLeFundamentalSetStatement.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThetaIntegralLeFundamentalSetStatement.lean#L13-L14

import Mathlib
import Definitions.hex_81.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaIntegralLeFundamentalSet
import Definitions.hex_87.hex_79.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__WeilThetaConvergence_fa24687589fc1f8b
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_71.hex_55.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LintegralSiegelConeInvModulusLtTopWeilStatement
import Definitions.hex_fc.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaIntegralLeFundamentalSetStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.SiegelFormula
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.theta_integral_le_fundamental_set : ∀ (D : D7) (V : HSp D) (ν : Measure (GA D V)), ν.IsHaarMeasure → ∀ {n : ℕ} (φ : Mx D V.rank n → ℂ), Continuous φ → ∀ S : Set (GA D V), MeasurableSet S → (∀ g, ∃ γ ∈ GQ V, γ * g ∈ S) → absThetaInt V ν φ ≤ ∫⁻ g in S, absTheta V φ g ∂ν := by sorry

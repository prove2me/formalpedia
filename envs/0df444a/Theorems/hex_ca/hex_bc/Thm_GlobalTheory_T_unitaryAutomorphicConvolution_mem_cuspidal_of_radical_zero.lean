-- Prove2me | Theorems.hex_ca.hex_bc.Thm_GlobalTheory_T_unitaryAutomorphicConvolution_mem_cuspidal_of_radical_zero
-- name    : GlobalTheory.T.unitaryAutomorphicConvolution_mem_cuspidal_of_radical_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T17:51:38.354822+00:00
-- url     : https://prove2.me/theorems/cabc1cbd-2282-5dda-a3a0-a58de6962f97
-- title:
--   T: unitary Automorphic Convolution mem cuspidal of radical zero
-- statement:
--   The T construction uses the unitary Automorphic Convolution mem cuspidal of radical zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryAutomorphicConvolutionMemCuspidalOfRadicaStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryAutomorphicConvolutionMemCuspidalOfRadicaStatement.lean#L11-L12

import Mathlib
import Definitions.hex_95.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryAutomorphicConvolutionMemCuspidalOfRadica
import Definitions.hex_e0.hex_c7.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspidalNoRadicalFixed
import Definitions.hex_4a.hex_12.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_CuspDiscreteDecompositionOfTraceClass
import Definitions.hex_c0.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryAutomorphicConvolutionMemCuspidalOfRadicaStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Cusp GlobalTheory.IndefiniteRowSideFullHecke.CuspidalNoRadicalFixed
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.unitaryAutomorphicConvolution_mem_cuspidal_of_radical_zero : ∀ (D : D7) (V : HSp D) (μ : Measure (GA D V)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant], ∀ f ∈ CcGA V, RadicalIntegralsVanish V f → ∀ F : DividedPowerChartLift V μ, RopG V μ f F ∈ L2cusp V μ := by sorry

-- Prove2me | Theorems.hex_be.hex_1d.Thm_GlobalTheory_RopCusp_ropG_mem_L2cusp
-- name    : GlobalTheory.RopCusp.ropG_mem_L2cusp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T17:17:00.77792+00:00
-- url     : https://prove2.me/theorems/be1d305f-44c1-5021-81cf-b1baf5d78dd0
-- title:
--   Rop Cusp: rop G mem L2cusp
-- statement:
--   The Rop Cusp construction uses the rop G mem L2cusp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryAutomorphicConvolutionMemCuspidalOfRadica.lean#L15-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryAutomorphicConvolutionMemCuspidalOfRadica.lean#L15-L28

import Mathlib
import Definitions.hex_e0.hex_c7.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspidalNoRadicalFixed
import Definitions.hex_4a.hex_12.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_CuspDiscreteDecompositionOfTraceClass
import Definitions.hex_7a.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralMulEqZeroOfCosetIntegralEqZeroStatement
import Definitions.hex_43.hex_08.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConstantTermLocallyIntegrableStatement
import Definitions.hex_28.hex_18.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RightRegularOperatorRepresentedContinuousStatement
import Definitions.hex_95.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryAutomorphicConvolutionMemCuspidalOfRadica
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
open GlobalTheory GlobalTheory.RopCusp

theorem GlobalTheory.RopCusp.ropG_mem_L2cusp : ∀ (D : D7) (V : HSp D) (μ : Measure (GA D V)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant],
    ∀ f ∈ CcGA V, RadicalIntegralsVanish V f → ∀ F : DividedPowerChartLift V μ, RopG V μ f F ∈ L2cusp V μ := by sorry

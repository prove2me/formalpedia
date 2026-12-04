-- Prove2me | Theorems.hex_6f.hex_86.Thm_Gp91_GlobalTheory_BesselNorm_fdegHC_pos
-- name    : Gp91.GlobalTheory.BesselNorm.fdegHC_pos
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T04:05:17.837026+00:00
-- url     : https://prove2.me/theorems/6f864604-62f2-5efd-8360-b6963ea82382
-- title:
--   Bessel Norm: fdeg HC pos
-- statement:
--   The Bessel Norm construction uses the fdeg HC pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/PieriRules/ThetaBesselIsometries/BesselGapDimensionFormula.lean#L29-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/PieriRules/ThetaBesselIsometries/BesselGapDimensionFormula.lean#L29-L37

import Mathlib
import Definitions.hex_d0.hex_c0.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_Imports
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_c2.hex_ad.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_DiscreteSeriesUnitarySmoothBasic
import Definitions.hex_a8.hex_74.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_HaarEqSmul
import Definitions.hex_89.hex_5b.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_WeilFormulaIntegrableComplexImports
import Definitions.hex_53.hex_ec.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_BesselGapVanishingStatement
import Definitions.hex_98.hex_3f.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_GapCoefficientBoundStatement
import Definitions.hex_0d.hex_d3.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_GapCoefficientBoundDualStatement
import Definitions.hex_4f.hex_4a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ReproducingFormulaReduction
import Definitions.hex_96.hex_7d.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_IsDSOfIsDG
import Definitions.hex_08.hex_03.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_BesselGapDimensionFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Gp91
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open Gp91.GlobalTheory Gp91.GlobalTheory.BesselNorm
open Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MatrixMultiplicationContinuity

theorem Gp91.GlobalTheory.BesselNorm.fdegHC_pos {n : ℕ} (lam : Fin n → ℝ) (hlam : Function.Injective lam) :
    0 < Formalism.QuantumDeterminants.fdegHC lam := by sorry

-- Prove2me | Theorems.hex_70.hex_9f.Thm_GlobalTheory_ColParam_enum_plus
-- name    : GlobalTheory.ColParam.enum_plus
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:09:08.284046+00:00
-- url     : https://prove2.me/theorems/709fb4e7-1f7e-5f83-bdde-4e97290967ee
-- title:
--   Col Param: enum plus
-- statement:
--   The Col Param construction uses the enum plus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GridRowRealParameterSuccAllPlusLowestWeights.lean#L151-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GridRowRealParameterSuccAllPlusLowestWeights.lean#L151-L174

import Mathlib
import Definitions.hex_11.hex_52.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NodeYPredEqChainVertexAtRowZeroLast
import Definitions.hex_42.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LastStepParametersPartitionExtendedByZeros
import Definitions.hex_41.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LeastSplitAuxiliaryPrimeThetaChainSpec
import Definitions.hex_da.hex_66.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridRowRealParameterSuccAllPlusLowestWeights
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum GlobalTheory.Chain GlobalTheory.CompactHowe Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.ColParam
open GlobalTheory.Grid Finset

theorem GlobalTheory.ColParam.enum_plus {n : ℕ} {E : Finset ℚ} {lam : Fin n → ℝ} {ε : Fin n → Bool}
    (h : Formalism.L2.Theta.IsEnum (GlobalTheory.SignedHC.plus E) lam ε) :
    ε = Formalism.MainNotions.S.allPos n ∧ E.card = n ∧ ∀ x : ℝ, x ∈ Set.range lam ↔ ∃ y ∈ E, x = (y : ℝ) := by sorry

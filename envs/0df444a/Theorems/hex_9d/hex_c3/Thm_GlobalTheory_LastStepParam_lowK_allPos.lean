-- Prove2me | Theorems.hex_9d.hex_c3.Thm_GlobalTheory_LastStepParam_lowK_allPos
-- name    : GlobalTheory.LastStepParam.lowK_allPos
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T19:17:45.301133+00:00
-- url     : https://prove2.me/theorems/9dc3ce72-8807-5df7-b79a-397cc890c268
-- title:
--   Last Step Param: low K all Pos
-- statement:
--   The Last Step Param construction uses the low K all Pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LastStepParametersPartitionExtendedByZeros.lean#L12-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LastStepParametersPartitionExtendedByZeros.lean#L12-L23

import Mathlib
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_62.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TotalDegreeSubstFLe
import Definitions.hex_63.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HcParameterEAddHalfShiftLeBSucc
import Definitions.hex_42.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LastStepParametersPartitionExtendedByZeros
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum GlobalTheory.Chain GlobalTheory.CompactHowe Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LastStepParam

theorem GlobalTheory.LastStepParam.lowK_allPos {n : ℕ} (lam : Fin n → ℝ) (a : Fin n) :
    Formalism.QuantumDeterminants.lowK (allPos n) lam a = lam a - ((n : ℝ) - 1) / 2 + ((a : ℕ) : ℝ) := by sorry

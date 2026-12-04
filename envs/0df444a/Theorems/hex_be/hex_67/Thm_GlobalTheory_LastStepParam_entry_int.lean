-- Prove2me | Theorems.hex_be.hex_67.Thm_GlobalTheory_LastStepParam_entry_int
-- name    : GlobalTheory.LastStepParam.entry_int
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T03:28:54.506191+00:00
-- url     : https://prove2.me/theorems/be6779a1-a6fd-5c0a-874c-1bd99fb90dd2
-- title:
--   Last Step Param: entry int
-- statement:
--   The Last Step Param construction uses the entry int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LastStepParametersPartitionExtendedByZeros.lean#L175-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LastStepParametersPartitionExtendedByZeros.lean#L175-L179

import Mathlib
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_62.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TotalDegreeSubstFLe
import Definitions.hex_63.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HcParameterEAddHalfShiftLeBSucc
import Definitions.hex_42.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LastStepParametersPartitionExtendedByZeros
import Theorems.hex_90.hex_fa.Thm_GlobalTheory_ForcedWeights_entry_int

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

theorem GlobalTheory.LastStepParam.entry_int {R : Ranks} (P : HCParam R) (j : ℕ) (y : ℚ) (h : IsEntry P j y) : ∃ z : ℤ, y = z := by sorry

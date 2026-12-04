-- Prove2me | Theorems.hex_65.hex_53.Thm_GlobalTheory_LastStepParam_entry_ge
-- name    : GlobalTheory.LastStepParam.entry_ge
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T03:28:56.380718+00:00
-- url     : https://prove2.me/theorems/6553b6e0-32c9-501b-ab1c-bf2696f72ff5
-- title:
--   Last Step Param: entry ge
-- statement:
--   The Last Step Param construction uses the entry ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LastStepParametersPartitionExtendedByZeros.lean#L181-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LastStepParametersPartitionExtendedByZeros.lean#L181-L191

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

theorem GlobalTheory.LastStepParam.entry_ge {R : Ranks} (P : HCParam R) (k : Fin R.m) (hk : (k : ℕ) + 1 = R.m) (y : ℚ)
    (h : IsEntry P k y) : -P.e k + ((R.t : ℚ) + 3) / 2 ≤ y := by sorry

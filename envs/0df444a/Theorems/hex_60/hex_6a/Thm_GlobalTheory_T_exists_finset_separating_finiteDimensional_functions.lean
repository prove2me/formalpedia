-- Prove2me | Theorems.hex_60.hex_6a.Thm_GlobalTheory_T_exists_finset_separating_finiteDimensional_functions
-- name    : GlobalTheory.T.exists_finset_separating_finiteDimensional_functions
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:04:52.118162+00:00
-- url     : https://prove2.me/theorems/606aa611-b41c-5e27-a74e-641309b2f938
-- title:
--   T: exists finset separating finite Dimensional functions
-- statement:
--   The T construction uses the exists finset separating finite Dimensional functions property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFinsetSeparatingFiniteDimensionalFunctionsStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFinsetSeparatingFiniteDimensionalFunctionsStatement.lean#L7-L8

import Mathlib
import Definitions.hex_08.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinsetSeparatingFiniteDimensionalFunctions
import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_b8.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinsetSeparatingFiniteDimensionalFunctionsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_finset_separating_finiteDimensional_functions : ∀ (K : Type) (W : Submodule ℂ (K → ℂ)), FiniteDimensional ℂ W → ∃ s : Finset K, ∀ w ∈ W, (∀ k ∈ s, w k = 0) → w = 0 := by sorry

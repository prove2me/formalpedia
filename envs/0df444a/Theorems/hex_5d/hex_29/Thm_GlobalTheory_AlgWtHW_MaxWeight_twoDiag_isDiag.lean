-- Prove2me | Theorems.hex_5d.hex_29.Thm_GlobalTheory_AlgWtHW_MaxWeight_twoDiag_isDiag
-- name    : GlobalTheory.AlgWtHW.MaxWeight.twoDiag_isDiag
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:54:08.867509+00:00
-- url     : https://prove2.me/theorems/5d293877-087e-5203-83df-572d8cb77266
-- title:
--   Max Weight: two Diag is Diag
-- statement:
--   The Max Weight construction uses the two Diag is Diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsTorusWeightMaximizingWeightedSum.lean#L23-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsTorusWeightMaximizingWeightedSum.lean#L23-L23

import Mathlib
import Definitions.hex_e1.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPolyRep
import Definitions.hex_d8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTorusWeightMaximizingWeightedSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.AlgWtHW
open GlobalTheory GlobalTheory.AlgWtHW GlobalTheory.AlgWtHW.MaxWeight

theorem GlobalTheory.AlgWtHW.MaxWeight.twoDiag_isDiag (n : ℕ) : (twoDiag n).val.IsDiag := by sorry

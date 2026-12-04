-- Prove2me | Theorems.hex_79.hex_00.Thm_GlobalTheory_T_pseudoUnitary_offDiag_norm_sq_zero_iff_mem_maxCompact
-- name    : GlobalTheory.T.pseudoUnitary_offDiag_norm_sq_zero_iff_mem_maxCompact
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T14:19:24.279857+00:00
-- url     : https://prove2.me/theorems/79007006-a0be-507f-8c86-9ed79220cb82
-- title:
--   T: pseudo Unitary off Diag norm sq zero iff mem max Compact
-- statement:
--   The T construction uses the pseudo Unitary off Diag norm sq zero iff mem max Compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PseudoUnitaryOffDiagNormSqZeroIffMemMaxCompactStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PseudoUnitaryOffDiagNormSqZeroIffMemMaxCompactStatement.lean#L7-L8

import Mathlib
import Definitions.hex_74.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PseudoUnitaryOffDiagNormSqZeroIffMemMaxCompact
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_9c.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PseudoUnitaryOffDiagNormSqZeroIffMemMaxCompactStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open Formalism.REAL (UJ KG toM toMK muK expG inG Jm Kset)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.pseudoUnitary_offDiag_norm_sq_zero_iff_mem_maxCompact : ∀ (n : ℕ) (ε : Fin n → Bool) (g : UJ ε), ∑ z : {z : Fin n × Fin n // ε z.1 = true ∧ ε z.2 = false}, ‖(toM g) z.1.1 z.1.2‖ ^ 2 = 0 ↔ g ∈ KG ε := by sorry

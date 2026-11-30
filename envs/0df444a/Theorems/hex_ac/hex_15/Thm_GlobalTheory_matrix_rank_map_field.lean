-- Prove2me | Theorems.hex_ac.hex_15.Thm_GlobalTheory_matrix_rank_map_field
-- name    : GlobalTheory.matrix_rank_map_field
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T18:21:16.042129+00:00
-- url     : https://prove2.me/theorems/ac15ef02-fb4a-47ff-9642-9b9cef6d8409
-- title:
--   Global Theory: matrix rank map field
-- statement:
--   The Global Theory construction uses the matrix rank map field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MatrixRankMapField.lean#L11-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MatrixRankMapField.lean#L11-L34

import Mathlib
import Definitions.hex_80.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MatrixRankMapField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory

theorem GlobalTheory.matrix_rank_map_field {K L : Type} [Field K] [Field L] (φ : K →+* L) {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) : (M.map φ).rank = M.rank := by sorry

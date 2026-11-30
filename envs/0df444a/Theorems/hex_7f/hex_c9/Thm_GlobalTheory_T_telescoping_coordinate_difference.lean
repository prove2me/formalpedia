-- Prove2me | Theorems.hex_7f.hex_c9.Thm_GlobalTheory_T_telescoping_coordinate_difference
-- name    : GlobalTheory.T.telescoping_coordinate_difference
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:36:58.901843+00:00
-- url     : https://prove2.me/theorems/7fc98651-95b4-4905-bc2d-2f8859b5ab90
-- title:
--   T: telescoping coordinate difference
-- statement:
--   The T construction uses the telescoping coordinate difference property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/TelescopingCoordinateDifferenceStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/TelescopingCoordinateDifferenceStatement.lean#L5-L6

import Mathlib
import Definitions.hex_4e.hex_25.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TelescopingCoordinateDifference
import Definitions.hex_1c.hex_41.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TelescopingCoordinateDifferenceStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.telescoping_coordinate_difference : ∀ (α : Type) (n : ℕ) (F : (Fin n → α) → ℝ) (a b : Fin n → α), F a - F b = ∑ i : Fin n, (F (fun j => if j < i then b j else a j) - F (fun j => if j ≤ i then b j else a j)) := by sorry

-- Prove2me | Theorems.hex_c9.hex_ad.Thm_GlobalTheory_T_exists_invertible_matrix_last_line_given
-- name    : GlobalTheory.T.exists_invertible_matrix_last_line_given
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:59:28.9327+00:00
-- url     : https://prove2.me/theorems/c9ad5b33-7bc9-5333-aa71-bd28bd2f0d0e
-- title:
--   T: exists invertible matrix last line given
-- statement:
--   The T construction uses the exists invertible matrix last line given property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsInvertibleMatrixLastLineGivenStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsInvertibleMatrixLastLineGivenStatement.lean#L7-L8

import Mathlib
import Definitions.hex_42.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsInvertibleMatrixLastLineGiven
import Mathlib
import Definitions.hex_53.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUnipMir
import Definitions.hex_d4.hex_22.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsInvertibleMatrixLastLineGivenStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.BZMir GroundTheory.LocalField Matrix GlobalTheory.CompanionTheory.MirFourier
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_invertible_matrix_last_line_given : ∀ (k : Type) [Field k] (m : ℕ) (a : Fin (m + 1) → k), a ≠ 0 → ∃ g : GL (Fin (m + 1)) k, ∀ j, (g : Matrix (Fin (m + 1)) (Fin (m + 1)) k) (Fin.last m) j = a j := by sorry

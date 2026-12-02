-- Prove2me | Theorems.hex_a2.hex_01.Thm_SquareMaximality_squareMaximality
-- name    : SquareMaximality.squareMaximality
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T15:26:16.051728+00:00
-- url     : https://prove2.me/theorems/a20199f8-d14c-5dab-b62b-e59c88866d03
-- title:
--   Square Maximality: square Maximality
-- statement:
--   Among induced square-lattice graphs on `n ^ 2` vertices, the `n × n`
--   square has maximal spanning-tree count.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Theorem.lean#L27-L30
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Theorem.lean#L27-L30

import Definitions.hex_4e.hex_1d.Def_SquareMaximality_Paper
import Definitions.hex_bd.hex_cd.Def_SquareMaximality_Theorem
import Theorems.hex_32.hex_96.Thm_SquareMaximality_PaperStagedInputs_squareMaximality
import Theorems.hex_95.hex_c9.Thm_SquareMaximality_StagedEqualityInputs_squareMaximality

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
universe uV uE

theorem SquareMaximality.squareMaximality
    {n : ℕ} (hn : 0 < n) (S : Finset Point) (hcard : S.card = n ^ 2) :
    tau S ≤ tauRect n n := by sorry

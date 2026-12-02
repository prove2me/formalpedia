-- Prove2me | Theorems.hex_56.hex_79.Thm_SquareMaximalityPalomar_equality_iff_latticeSquare
-- name    : SquareMaximalityPalomar.equality_iff_latticeSquare
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T15:29:21.713954+00:00
-- url     : https://prove2.me/theorems/567961c7-a778-5b78-9ac8-87f1324ac634
-- title:
--   Square Maximality Palomar: equality iff lattice Square
-- statement:
--   Equality holds exactly for a translate of the standard `n × n` lattice
--   square.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/Solution.lean#L25-L30
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/Solution.lean#L25-L30

import Definitions.hex_c3.hex_93.Def_SquareMaximalityPalomar_Public
import Definitions.hex_bd.hex_cd.Def_SquareMaximality_Theorem
import Definitions.hex_6e.hex_6d.Def_SquareMaximality_Solution
import Theorems.hex_8c.hex_4e.Thm_SquareMaximality_PaperStagedInputs_equality_iff_latticeSquare
import Theorems.hex_f6.hex_5a.Thm_SquareMaximality_StagedEqualityInputs_equality_iff_latticeSquare
import Theorems.hex_42.hex_a1.Thm_SquareMaximality_equality_iff_latticeSquare

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximalityPalomar

theorem SquareMaximalityPalomar.equality_iff_latticeSquare
    {n : ℕ} (hn : 0 < n) (S : Finset Point) (hcard : S.card = n ^ 2) :
    tau S = tauRect n n ↔ IsLatticeSquare S n := by sorry

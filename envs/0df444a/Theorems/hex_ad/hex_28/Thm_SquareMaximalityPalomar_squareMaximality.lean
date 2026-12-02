-- Prove2me | Theorems.hex_ad.hex_28.Thm_SquareMaximalityPalomar_squareMaximality
-- name    : SquareMaximalityPalomar.squareMaximality
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T15:29:42.627877+00:00
-- url     : https://prove2.me/theorems/ad283b78-fd73-582a-90da-7a94546898eb
-- title:
--   Square Maximality Palomar: square Maximality
-- statement:
--   Among induced square-lattice graphs on `n ^ 2` vertices, the `n × n`
--   square has maximal spanning-tree count.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/Solution.lean#L17-L21
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/Solution.lean#L17-L21

import Definitions.hex_c3.hex_93.Def_SquareMaximalityPalomar_Public
import Definitions.hex_bd.hex_cd.Def_SquareMaximality_Theorem
import Definitions.hex_6e.hex_6d.Def_SquareMaximality_Solution
import Theorems.hex_32.hex_96.Thm_SquareMaximality_PaperStagedInputs_squareMaximality
import Theorems.hex_95.hex_c9.Thm_SquareMaximality_StagedEqualityInputs_squareMaximality
import Theorems.hex_a2.hex_01.Thm_SquareMaximality_squareMaximality

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximalityPalomar

theorem SquareMaximalityPalomar.squareMaximality
    {n : ℕ} (hn : 0 < n) (S : Finset Point) (hcard : S.card = n ^ 2) :
    tau S ≤ tauRect n n := by sorry

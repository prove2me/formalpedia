-- Prove2me | Theorems.hex_c9.hex_48.Thm_SquareMaximality_Dual_product_squareGrid_prefixMultipliers
-- name    : SquareMaximality.Dual.product_squareGrid_prefixMultipliers
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:27:33.557286+00:00
-- url     : https://prove2.me/theorems/c948a2cb-8907-51e1-bdc8-3015f0a505f8
-- title:
--   Dual: product square Grid prefix Multipliers
-- statement:
--   The product of all words-on-a-page prefix multipliers of a positive
--   square is exactly its spanning-tree count.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappBulkGeometry.lean#L119-L125
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappBulkGeometry.lean#L119-L125

import Definitions.hex_4f.hex_45.Def_SquareMaximality_Dual_TappSeries
import Definitions.hex_a4.hex_c9.Def_SquareMaximality_Dual_TappBulkGeometry
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual

theorem SquareMaximality.Dual.product_squareGrid_prefixMultipliers {n : ℕ} (hn : 0 < n) :
    ∏ k ∈ Finset.range (Fintype.card (Fin n × Fin n)),
        wordsPrefixMultiplier (squareGrid n) (squareGridCoord n) k =
      tauRect n n := by sorry

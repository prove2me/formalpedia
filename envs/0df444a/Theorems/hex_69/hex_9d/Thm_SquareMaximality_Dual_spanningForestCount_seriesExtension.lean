-- Prove2me | Theorems.hex_69.hex_9d.Thm_SquareMaximality_Dual_spanningForestCount_seriesExtension
-- name    : SquareMaximality.Dual.spanningForestCount_seriesExtension
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:18:12.957733+00:00
-- url     : https://prove2.me/theorems/699d02ca-b750-5f65-9e5a-8eb3d45b0c4d
-- title:
--   Dual: spanning Forest Count series Extension
-- statement:
--   Exact finite count behind the series-extension rule.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappSeries.lean#L825-L834
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappSeries.lean#L825-L834

import Definitions.hex_c2.hex_17.Def_SquareMaximality_Dual_TappResistance
import Definitions.hex_75.hex_bf.Def_SquareMaximality_Boundary_TraceWalks
import Definitions.hex_4f.hex_45.Def_SquareMaximality_Dual_TappSeries
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open scoped BigOperators

theorem SquareMaximality.Dual.spanningForestCount_seriesExtension
    {V : Type*} [Fintype V] {P : SimpleGraph V} {v a b : V}
    (hva : v ≠ a) (hvb : v ≠ b) (hab : a ≠ b)
    (hv : P.IsIsolated v) (hPab : P.Reachable a b) :
    spanningForestCount (seriesExtension P v a b) =
      2 * spanningForestCount P + abTwoForestCount P a b := by sorry

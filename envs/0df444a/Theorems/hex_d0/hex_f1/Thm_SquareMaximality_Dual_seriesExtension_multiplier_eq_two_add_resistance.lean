-- Prove2me | Theorems.hex_d0.hex_f1.Thm_SquareMaximality_Dual_seriesExtension_multiplier_eq_two_add_resistance
-- name    : SquareMaximality.Dual.seriesExtension_multiplier_eq_two_add_resistance
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:18:13.510924+00:00
-- url     : https://prove2.me/theorems/d0f13495-b5a0-5f21-8533-9c2ad995a5dd
-- title:
--   Dual: series Extension multiplier eq two add resistance
-- statement:
--   The conventional effective-resistance series-extension identity.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappSeries.lean#L837-L848
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappSeries.lean#L837-L848

import Definitions.hex_c2.hex_17.Def_SquareMaximality_Dual_TappResistance
import Definitions.hex_75.hex_bf.Def_SquareMaximality_Boundary_TraceWalks
import Definitions.hex_4f.hex_45.Def_SquareMaximality_Dual_TappSeries
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open scoped BigOperators

theorem SquareMaximality.Dual.seriesExtension_multiplier_eq_two_add_resistance
    {V : Type*} [Fintype V] {P : SimpleGraph V} {v a b : V}
    (hva : v ≠ a) (hvb : v ≠ b) (hab : a ≠ b)
    (hv : P.IsIsolated v) (hPab : P.Reachable a b) :
    (spanningForestCount (seriesExtension P v a b) : ℝ) /
        spanningForestCount P =
      2 + twoForestResistance P a b := by sorry

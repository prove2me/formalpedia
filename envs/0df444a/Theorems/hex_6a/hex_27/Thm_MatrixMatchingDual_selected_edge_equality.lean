-- Prove2me | Theorems.hex_6a.hex_27.Thm_MatrixMatchingDual_selected_edge_equality
-- name    : MatrixMatchingDual.selected_edge_equality
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T08:44:11.538362+00:00
-- url     : https://prove2.me/theorems/6a271f14-737c-4ef6-85d5-d73a416bd50c
-- title:
--   MatchingDual: Selected edge equality
-- statement:
--   Tight selected edges attain equality before adding unused prices.
--
--   Weak duality and optimality certificates for finite weighted matching.
--
--   [Original Lean source](https://github.com/CrocSwap/integer-mult-bounds/blob/7c49fe32c55de02c2c873655c804b16e4c3fef0a/research/matrix-exponent-synthesis/MatchingDual.lean#L97-L109). Imported from CrocSwap/integer-mult-bounds at `7c49fe32c55d`. Original work by Alejandro Zarzuelo Urdiales, with the assistance and predecessor credits recorded in the source provenance. [Attribution notice](https://github.com/CrocSwap/integer-mult-bounds/blob/7c49fe32c55de02c2c873655c804b16e4c3fef0a/NOTICE). Apache-2.0. Imported by marwahaha using lean-splitter.
-- source:
--   https://github.com/CrocSwap/integer-mult-bounds/blob/7c49fe32c55de02c2c873655c804b16e4c3fef0a/research/matrix-exponent-synthesis/MatchingDual.lean#L97-L109 | Apache-2.0 | CrocSwap contributors; see pinned NOTICE | lean-splitter import, independently validated on Hetzner

import Std
import Definitions.hex_bd.hex_fd.Def_MatchingDual
set_option autoImplicit true
open MatrixMatchingDual

theorem MatrixMatchingDual.selected_edge_equality (edges : List Edge)
    (h : ∀ e ∈ edges, e.rowPrice+e.columnPrice = e.cost) :
    rowSum edges+selectedSum edges = costSum edges := by sorry

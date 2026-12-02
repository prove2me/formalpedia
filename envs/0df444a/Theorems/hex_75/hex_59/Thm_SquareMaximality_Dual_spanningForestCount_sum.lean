-- Prove2me | Theorems.hex_75.hex_59.Thm_SquareMaximality_Dual_spanningForestCount_sum
-- name    : SquareMaximality.Dual.spanningForestCount_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:23:41.985704+00:00
-- url     : https://prove2.me/theorems/755973e1-4bae-5492-9762-b57e19abf046
-- title:
--   Dual: spanning Forest Count sum
-- statement:
--   Maximal-forest counts multiply over disjoint graph sums.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Rayleigh.lean#L1670-L1676
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Rayleigh.lean#L1670-L1676

import Definitions.hex_4f.hex_45.Def_SquareMaximality_Dual_TappSeries
import Definitions.hex_83.hex_99.Def_SquareMaximality_Dual_PlanarComplement
import Definitions.hex_ee.hex_0a.Def_SquareMaximality_Inputs_MatrixTree
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Definitions.hex_aa.hex_48.Def_SquareMaximality_Dual_Rayleigh
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open scoped BigOperators Matrix
open Multigraph Multigraph.LabeledMultigraph
universe u

theorem SquareMaximality.Dual.spanningForestCount_sum
    {V W : Type*} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    spanningForestCount (G ⊕g H) =
      spanningForestCount G * spanningForestCount H := by sorry

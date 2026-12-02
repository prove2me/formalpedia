-- Prove2me | Theorems.hex_62.hex_3a.Thm_SquareMaximality_Dual_abTwoForestCount_sum_inl
-- name    : SquareMaximality.Dual.abTwoForestCount_sum_inl
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:23:50.557153+00:00
-- url     : https://prove2.me/theorems/623ab6fd-d636-5988-996c-7a7681efe5a4
-- title:
--   Dual: ab Two Forest Count sum inl
-- statement:
--   Separating two-forest counts multiply by the forest count of components
--   disjoint from the terminals.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Rayleigh.lean#L1788-L1794
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Rayleigh.lean#L1788-L1794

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

theorem SquareMaximality.Dual.abTwoForestCount_sum_inl
    {V W : Type*} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) (a b : V) :
    abTwoForestCount (G ⊕g H) (Sum.inl a) (Sum.inl b) =
      abTwoForestCount G a b * spanningForestCount H := by sorry

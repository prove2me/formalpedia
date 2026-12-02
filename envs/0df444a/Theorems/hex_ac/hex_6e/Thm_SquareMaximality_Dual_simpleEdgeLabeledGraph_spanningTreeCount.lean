-- Prove2me | Theorems.hex_ac.hex_6e.Thm_SquareMaximality_Dual_simpleEdgeLabeledGraph_spanningTreeCount
-- name    : SquareMaximality.Dual.simpleEdgeLabeledGraph_spanningTreeCount
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:22:43.147051+00:00
-- url     : https://prove2.me/theorems/ac6e2d2c-ed0d-58e3-be8f-31c018acd8d5
-- title:
--   Dual: simple Edge Labeled Graph spanning Tree Count
-- statement:
--   For a connected simple graph, its maximal-forest count is exactly the
--   labelled spanning-tree count of its canonical edge labelling.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Rayleigh.lean#L138-L150
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Rayleigh.lean#L138-L150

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

theorem SquareMaximality.Dual.simpleEdgeLabeledGraph_spanningTreeCount
    {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : G.Connected) :
    (simpleEdgeLabeledGraph G).spanningTreeCount = spanningForestCount G := by sorry

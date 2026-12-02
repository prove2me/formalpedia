-- Prove2me | Theorems.hex_68.hex_8d.Thm_SquareMaximality_Dual_twoForestResistance_antitone_embedding_reachable
-- name    : SquareMaximality.Dual.twoForestResistance_antitone_embedding_reachable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:26:25.996165+00:00
-- url     : https://prove2.me/theorems/688d1271-56b4-5b47-a3a2-dc0cc7163a8c
-- title:
--   Dual: two Forest Resistance antitone embedding reachable
-- statement:
--   Rayleigh monotonicity for a possibly disconnected source graph.  Only
--   the component containing the terminals is retained; all other components
--   cancel by `twoForestResistance_eq_reachableComponent`.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Rayleigh.lean#L2059-L2090
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Rayleigh.lean#L2059-L2090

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

theorem SquareMaximality.Dual.twoForestResistance_antitone_embedding_reachable
    (hMatrixTree : LabeledMultigraphCofactorInput.{0, 0})
    {V W : Type} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : InjectiveGraphHom G H) (hH : H.Connected)
    (a b : V) (hab : a ≠ b) (habReach : G.Reachable a b)
    (hGnotadj : ¬G.Adj a b)
    (hHnotadj : ¬H.Adj (e.toEmbedding a) (e.toEmbedding b)) :
    twoForestResistance H (e.toEmbedding a) (e.toEmbedding b) ≤
      twoForestResistance G a b := by sorry

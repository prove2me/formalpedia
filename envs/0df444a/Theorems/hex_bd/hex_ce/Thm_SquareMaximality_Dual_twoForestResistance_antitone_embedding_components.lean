-- Prove2me | Theorems.hex_bd.hex_ce.Thm_SquareMaximality_Dual_twoForestResistance_antitone_embedding_components
-- name    : SquareMaximality.Dual.twoForestResistance_antitone_embedding_components
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:26:33.780527+00:00
-- url     : https://prove2.me/theorems/bdce6620-2379-579f-8a71-7db2fac36b72
-- title:
--   Dual: two Forest Resistance antitone embedding components
-- statement:
--   Fully componentwise Rayleigh monotonicity: neither ambient graph need
--   be connected, provided its two displayed terminals lie in one component.
--   Unrelated components cancel on both sides.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Rayleigh.lean#L2113-L2153
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Rayleigh.lean#L2113-L2153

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

theorem SquareMaximality.Dual.twoForestResistance_antitone_embedding_components
    (hMatrixTree : LabeledMultigraphCofactorInput.{0, 0})
    {V W : Type} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : InjectiveGraphHom G H)
    (a b : V) (hab : a ≠ b)
    (hGReach : G.Reachable a b)
    (hHReach : H.Reachable (e.toEmbedding a) (e.toEmbedding b))
    (hGnotadj : ¬G.Adj a b)
    (hHnotadj : ¬H.Adj (e.toEmbedding a) (e.toEmbedding b)) :
    twoForestResistance H (e.toEmbedding a) (e.toEmbedding b) ≤
      twoForestResistance G a b := by sorry

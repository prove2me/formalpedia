-- Prove2me | Theorems.hex_64.hex_e4.Thm_SquareMaximality_Dual_twoForestResistance_antitone_embedding
-- name    : SquareMaximality.Dual.twoForestResistance_antitone_embedding
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:22:50.467076+00:00
-- url     : https://prove2.me/theorems/64e4a7ac-e9e2-58da-85bf-85423b9aa302
-- title:
--   Dual: two Forest Resistance antitone embedding
-- statement:
--   Rayleigh monotonicity across an injective graph embedding.  This form
--   allows a canonical exhaustion to have additional vertices as well as
--   additional edges.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Rayleigh.lean#L986-L1009
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Rayleigh.lean#L986-L1009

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

theorem SquareMaximality.Dual.twoForestResistance_antitone_embedding
    (hCofactor : TwoForestCofactorInput)
    {V W : Type} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : InjectiveGraphHom G H) (hG : G.Connected) (hH : H.Connected)
    (a b : V) (hab : a ≠ b) (hGnotadj : ¬G.Adj a b)
    (hHnotadj : ¬H.Adj (e.toEmbedding a) (e.toEmbedding b)) :
    twoForestResistance H (e.toEmbedding a) (e.toEmbedding b) ≤
      twoForestResistance G a b := by sorry

-- Prove2me | Theorems.hex_72.hex_cb.Thm_SquareMaximality_Dual_rayleighReducedLaplacian_posDef
-- name    : SquareMaximality.Dual.rayleighReducedLaplacian_posDef
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:22:42.903366+00:00
-- url     : https://prove2.me/theorems/72cbf9a8-0950-5fdc-8010-01000adafca5
-- title:
--   Dual: rayleigh Reduced Laplacian pos Def
-- statement:
--   The Dual construction uses the rayleigh Reduced Laplacian pos Def property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Rayleigh.lean#L611-L626
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Rayleigh.lean#L611-L626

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

theorem SquareMaximality.Dual.rayleighReducedLaplacian_posDef
    (hCofactor : TwoForestCofactorInput)
    {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (a b : V) (hab : a ≠ b)
    (hnotadj : ¬G.Adj a b) :
    (rayleighReducedLaplacian G b).PosDef := by sorry

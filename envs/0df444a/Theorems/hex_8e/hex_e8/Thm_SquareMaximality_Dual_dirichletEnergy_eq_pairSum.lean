-- Prove2me | Theorems.hex_8e.hex_e8.Thm_SquareMaximality_Dual_dirichletEnergy_eq_pairSum
-- name    : SquareMaximality.Dual.dirichletEnergy_eq_pairSum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:22:48.155717+00:00
-- url     : https://prove2.me/theorems/8ee8b2ed-5cf8-5bed-ae35-691229e7c1ef
-- title:
--   Dual: dirichlet Energy eq pair Sum
-- statement:
--   The Dual construction uses the dirichlet Energy eq pair Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Rayleigh.lean#L728-L732
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Rayleigh.lean#L728-L732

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

theorem SquareMaximality.Dual.dirichletEnergy_eq_pairSum
    {V : Type*} [Fintype V] (G : SimpleGraph V) (f : V → ℝ) :
    dirichletEnergy G f =
      (∑ p ∈ adjacencyPairFinset G, (f p.1 - f p.2) ^ 2) / 2 := by sorry

-- Prove2me | Theorems.hex_bd.hex_95.Thm_LeanPool_DrossFractionalTriangleDecomposition_triWeight_coverage
-- name    : LeanPool.DrossFractionalTriangleDecomposition.triWeight_coverage
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T20:26:28.495859+00:00
-- url     : https://prove2.me/theorems/bd959f70-3036-5aeb-9a6b-2f8ec200031c
-- title:
--   Dross Fractional Triangle Decomposition: tri Weight coverage
-- statement:
--   The reconstructed triangle weights sum to one on each graph edge.
--
--   Source: https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/Coverage.lean#L65-L98
-- source:
--   https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/Coverage.lean#L65-L98

module
public import Definitions.hex_be.hex_aa.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_Cancellation
public import Definitions.hex_a5.hex_e3.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_TransferBound
public import Mathlib.Tactic.Ring
public import Definitions.hex_6b.hex_62.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_Coverage
set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem LeanPool.DrossFractionalTriangleDecomposition.triWeight_coverage (G : SimpleGraph V) [DecidableRel G.Adj] (wΔ : ℝ)
    (hbal : ∑ e ∈ G.edgeFinset, ((triThrough G e : ℝ) * wΔ - 1) = 0)
    (F : Contrib.MaxFlowMinCut.Flow (drossNet G wΔ))
    (hF : F.value = demand G wΔ) (e : Sym2 V) (he : e ∈ G.edgeFinset) :
    (∑ t ∈ G.cliqueFinset 3, if e ∈ triEdges t then triWeight G wΔ F t else 0) = 1 := by sorry

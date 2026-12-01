-- Prove2me | Theorems.hex_4a.hex_0b.Thm_LeanPool_DrossFractionalTriangleDecomposition_triWeight_transfer_eq
-- name    : LeanPool.DrossFractionalTriangleDecomposition.triWeight_transfer_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T20:26:29.005159+00:00
-- url     : https://prove2.me/theorems/4a0bddb2-bcbe-5a3b-9324-42ae6127266c
-- title:
--   Dross Fractional Triangle Decomposition: tri Weight transfer eq
-- statement:
--   The total K₄ transfer through a fixed graph edge is twice its flow excess.
--
--   Source: https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/Coverage.lean#L27-L62
-- source:
--   https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/Coverage.lean#L27-L62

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

theorem LeanPool.DrossFractionalTriangleDecomposition.triWeight_transfer_eq (G : SimpleGraph V) [DecidableRel G.Adj] (wΔ : ℝ)
    (hbal : ∑ e ∈ G.edgeFinset, ((triThrough G e : ℝ) * wΔ - 1) = 0)
    (F : Contrib.MaxFlowMinCut.Flow (drossNet G wΔ))
    (hF : F.value = demand G wΔ) (e : Sym2 V) (he : e ∈ G.edgeFinset) :
    (∑ t ∈ G.cliqueFinset 3, if e ∈ triEdges t then
      (∑ e'' ∈ triEdges t, ∑ e' : Sym2 V,
        (if K4pair G e'' e' ∧ ∃ v, v ∈ t ∧ v ∈ e' ∧ v ∉ e'' then
          F.f (Ghat.edge e'') (Ghat.edge e') else 0)) else 0) =
      2 * ((triThrough G e : ℝ) * wΔ - 1) := by sorry

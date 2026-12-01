-- Prove2me | Theorems.hex_98.hex_32.Thm_LeanPool_DrossFractionalTriangleDecomposition_hkey_double
-- name    : LeanPool.DrossFractionalTriangleDecomposition.hkey_double
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T20:24:52.595533+00:00
-- url     : https://prove2.me/theorems/98327c5a-0e67-570f-ade7-db12b515f68d
-- title:
--   Dross Fractional Triangle Decomposition: hkey double
-- statement:
--   Summing over triangles through `e`, each K₄-partner contributes twice.
--
--   Source: https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/DoubleCount.lean#L128-L161
-- source:
--   https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/DoubleCount.lean#L128-L161

module
public import Definitions.hex_4f.hex_10.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_FlowSaturation
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Definitions.hex_22.hex_be.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_DoubleCount
set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem LeanPool.DrossFractionalTriangleDecomposition.hkey_double (G : SimpleGraph V) [DecidableRel G.Adj] (wΔ : ℝ)
    (F : Contrib.MaxFlowMinCut.Flow (drossNet G wΔ)) (e : Sym2 V) :
    (∑ t ∈ G.cliqueFinset 3, if e ∈ triEdges t then
      (∑ e' : Sym2 V, if K4pair G e e' ∧ ∃ v, v ∈ t ∧ v ∈ e' ∧ v ∉ e then
        F.f (Ghat.edge e) (Ghat.edge e') else 0) else 0) =
      2 * ∑ e' : Sym2 V, F.f (Ghat.edge e) (Ghat.edge e') := by sorry

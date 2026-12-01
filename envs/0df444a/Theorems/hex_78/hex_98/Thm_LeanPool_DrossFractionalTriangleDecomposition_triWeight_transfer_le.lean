-- Prove2me | Theorems.hex_78.hex_98.Thm_LeanPool_DrossFractionalTriangleDecomposition_triWeight_transfer_le
-- name    : LeanPool.DrossFractionalTriangleDecomposition.triWeight_transfer_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T20:25:21.164522+00:00
-- url     : https://prove2.me/theorems/7898286b-ed33-58f5-b576-6d22707e3143
-- title:
--   Dross Fractional Triangle Decomposition: tri Weight transfer le
-- statement:
--   If no triangle has all three vertices of degree at least `δ(G)+2`,
--   the total rooted-K₄ flow transfer out of a triangle is at most `2 wΔ`.
--
--   Source: https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/TransferBound.lean#L29-L90
-- source:
--   https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/TransferBound.lean#L29-L90

module
public import Definitions.hex_07.hex_ee.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_K4PartnerCount
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Definitions.hex_a5.hex_e3.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_TransferBound
set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem LeanPool.DrossFractionalTriangleDecomposition.triWeight_transfer_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (wΔ : ℝ) (hwΔ : 0 < wΔ) (hmd2 : 2 ≤ G.minDegree)
    (F : Contrib.MaxFlowMinCut.Flow (drossNet G wΔ))
    (hNoHDT : ∀ u v w : V, G.Adj u v → G.Adj u w → G.Adj v w →
      G.minDegree + 2 ≤ G.degree u → G.minDegree + 2 ≤ G.degree v →
      G.minDegree + 2 ≤ G.degree w → False)
    (t : Finset V) (ht : t ∈ G.cliqueFinset 3) :
    (∑ e ∈ triEdges t, ∑ e' : Sym2 V,
      (if K4pair G e e' ∧ ∃ v, v ∈ t ∧ v ∈ e' ∧ v ∉ e then
        F.f (Ghat.edge e) (Ghat.edge e') else 0)) ≤ 2 * wΔ := by sorry

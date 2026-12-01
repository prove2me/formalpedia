-- Prove2me | Theorems.hex_54.hex_b0.Thm_LeanPool_DrossFractionalTriangleDecomposition_triWeight_nonneg
-- name    : LeanPool.DrossFractionalTriangleDecomposition.triWeight_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T20:25:20.660631+00:00
-- url     : https://prove2.me/theorems/54b07e9f-a13c-5efc-b81f-4b49a431f090
-- title:
--   Dross Fractional Triangle Decomposition: tri Weight nonneg
-- statement:
--   Each reconstructed triangle weight is nonnegative.
--
--   Source: https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/TransferBound.lean#L93-L104
-- source:
--   https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/TransferBound.lean#L93-L104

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

theorem LeanPool.DrossFractionalTriangleDecomposition.triWeight_nonneg (G : SimpleGraph V) [DecidableRel G.Adj]
    (wΔ : ℝ) (hwΔ : 0 < wΔ) (hmd2 : 2 ≤ G.minDegree)
    (F : Contrib.MaxFlowMinCut.Flow (drossNet G wΔ))
    (hNoHDT : ∀ u v w : V, G.Adj u v → G.Adj u w → G.Adj v w →
      G.minDegree + 2 ≤ G.degree u → G.minDegree + 2 ≤ G.degree v →
      G.minDegree + 2 ≤ G.degree w → False)
    (t : Finset V) : 0 ≤ triWeight G wΔ F t := by sorry

-- Prove2me | Theorems.hex_a4.hex_68.Thm_LeanPool_DrossFractionalTriangleDecomposition_cut_ge_M_exact
-- name    : LeanPool.DrossFractionalTriangleDecomposition.cut_ge_M_exact
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T20:28:54.002209+00:00
-- url     : https://prove2.me/theorems/a468ffef-b339-5c86-bfe7-e52d2a925129
-- title:
--   Dross Fractional Triangle Decomposition: cut ge M exact
-- statement:
--   The Dross Fractional Triangle Decomposition construction uses the cut ge M exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/ExactCutBound.lean#L28-L211
-- source:
--   https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/ExactCutBound.lean#L28-L211

module
public import Definitions.hex_e1.hex_8d.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_DeficientCutExact
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Definitions.hex_08.hex_03.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_ExactCutBound
set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem LeanPool.DrossFractionalTriangleDecomposition.cut_ge_M_exact (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : 9 * Fintype.card V ≤ 10 * G.minDegree) (wΔ : ℝ) (hwΔ : 0 < wΔ)
    (hbal : ∑ e ∈ G.edgeFinset, ((triThrough G e : ℝ) * wΔ - 1) = 0)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 10) (hn20 : 20 ≤ Fintype.card V) (hmd2 : 2 ≤ G.minDegree)
    (hδ_eq : (Fintype.card V : ℝ) - G.minDegree = δ * (Fintype.card V : ℝ))
    (hmbound : 2 * (G.edgeFinset.card : ℝ)
      ≤ (1 - δ + 2 * δ ^ 2) * (Fintype.card V : ℝ) ^ 2 + 4 + (Fintype.card V : ℝ)
        - 6 * δ * (Fintype.card V : ℝ))
    (C : Contrib.MaxFlowMinCut.Cut (drossNet G wΔ)) :
    demand G wΔ ≤ C.capacity := by sorry

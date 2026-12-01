-- Prove2me | Theorems.hex_c8.hex_4a.Thm_LeanPool_DrossFractionalTriangleDecomposition_complete_fractional
-- name    : LeanPool.DrossFractionalTriangleDecomposition.complete_fractional
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T20:30:03.795304+00:00
-- url     : https://prove2.me/theorems/c84af9a3-4902-51ae-aef6-39f2d27aeb9d
-- title:
--   Dross Fractional Triangle Decomposition: complete fractional
-- statement:
--   A graph with the maximum possible minimum degree has a fractional
--   triangle decomposition once it has at least three vertices.
--
--   Source: https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/CompleteCase.lean#L94-L99
-- source:
--   https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/CompleteCase.lean#L94-L99

module
public import Definitions.hex_2d.hex_71.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_DenseBase
public import Definitions.hex_e8.hex_17.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_CompleteCase
set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [Fintype V]

theorem LeanPool.DrossFractionalTriangleDecomposition.complete_fractional (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (hmin : G.minDegree = Fintype.card V - 1) (hcard : 3 ≤ Fintype.card V) :
    FractionalTriangleDecomp G := by sorry

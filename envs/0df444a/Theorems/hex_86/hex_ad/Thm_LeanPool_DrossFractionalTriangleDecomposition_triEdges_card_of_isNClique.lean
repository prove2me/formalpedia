-- Prove2me | Theorems.hex_86.hex_ad.Thm_LeanPool_DrossFractionalTriangleDecomposition_triEdges_card_of_isNClique
-- name    : LeanPool.DrossFractionalTriangleDecomposition.triEdges_card_of_isNClique
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T20:22:56.422049+00:00
-- url     : https://prove2.me/theorems/86ad85dd-c2d0-56ee-a007-dfe8a5fb219b
-- title:
--   Dross Fractional Triangle Decomposition: tri Edges card of is NClique
-- statement:
--   A triangle has three edges.
--
--   Source: https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Basic.lean#L31-L35
-- source:
--   https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Basic.lean#L31-L35

module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Definitions.hex_4d.hex_0a.Def_LeanPool_DrossFractionalTriangleDecomposition_Basic
set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [DecidableEq V]

theorem LeanPool.DrossFractionalTriangleDecomposition.triEdges_card_of_isNClique (G : SimpleGraph V)
    {t : Finset V} (ht : G.IsNClique 3 t) : (triEdges t).card = 3 := by sorry

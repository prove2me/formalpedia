-- Prove2me | Theorems.hex_8c.hex_09.Thm_LeanPool_DrossFractionalTriangleDecomposition_k4pair_iff_clique
-- name    : LeanPool.DrossFractionalTriangleDecomposition.k4pair_iff_clique
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T20:24:28.406327+00:00
-- url     : https://prove2.me/theorems/8c09a73b-df13-5ca8-8191-af52564946d4
-- title:
--   Dross Fractional Triangle Decomposition: k4pair iff clique
-- statement:
--   A rooted-K₄ pair on `uv` is exactly a 4-clique on the four endpoints.
--
--   Source: https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/FlowSaturation.lean#L57-L69
-- source:
--   https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/FlowSaturation.lean#L57-L69

module
public import Definitions.hex_cd.hex_05.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_DrossNetwork
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Definitions.hex_4f.hex_10.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_FlowSaturation
set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [DecidableEq V]

theorem LeanPool.DrossFractionalTriangleDecomposition.k4pair_iff_clique (G : SimpleGraph V) (u v c d : V) :
    K4pair G (s(u, v)) (s(c, d)) ↔ G.IsNClique 4 {u, v, c, d} := by sorry

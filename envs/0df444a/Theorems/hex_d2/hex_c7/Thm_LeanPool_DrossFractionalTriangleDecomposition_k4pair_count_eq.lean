-- Prove2me | Theorems.hex_d2.hex_c7.Thm_LeanPool_DrossFractionalTriangleDecomposition_k4pair_count_eq
-- name    : LeanPool.DrossFractionalTriangleDecomposition.k4pair_count_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T20:26:42.569325+00:00
-- url     : https://prove2.me/theorems/d2c781da-0767-5043-a339-70038c94bcab
-- title:
--   Dross Fractional Triangle Decomposition: k4pair count eq
-- statement:
--   **Bridge #K₄-partners = numK4Through.** For an edge `uv`, the number of edges forming a
--   rooted-K₄ pair with it equals `numK4Through G u v` (Spine's K₄ count, bounded below by A6).
--
--   Source: https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/CutBridges.lean#L63-L75
-- source:
--   https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/CutBridges.lean#L63-L75

module
public import Definitions.hex_6b.hex_62.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_Coverage
public import Definitions.hex_ee.hex_eb.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_K4Counting
public import Definitions.hex_76.hex_98.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_CutBridges
set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem LeanPool.DrossFractionalTriangleDecomposition.k4pair_count_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (huv : G.Adj u v) :
    (G.edgeFinset.filter (fun e' => K4pair G (s(u, v)) e')).card = numK4Through G u v := by sorry

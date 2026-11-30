-- Prove2me | Theorems.hex_6c.hex_1d.Thm_ErdosPaperI_FiniteLP_simplicial_cone_isClosed
-- name    : ErdosPaperI.FiniteLP.simplicial_cone_isClosed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:41:41.158583+00:00
-- url     : https://prove2.me/theorems/6c1d9f88-d059-433d-a820-c90092b4d9a0
-- title:
--   Finite LP: simplicial cone is Closed
-- statement:
--   A simplicial cone (nonnegative combinations of a linearly independent finite family) is
--   closed: it is the image of the closed nonnegative orthant under an injective (hence closed)
--   linear map.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/FiniteLPDuality.lean#L55-L93
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/FiniteLPDuality.lean#L55-L93

module
public import Mathlib
public import Definitions.hex_a5.hex_42.Def_ErdosPaperI_FiniteLPDuality
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators InnerProductSpace
open Finset
open FiniteLP

theorem ErdosPaperI.FiniteLP.simplicial_cone_isClosed {κ ι : Type*} [Fintype κ] [Fintype ι]
    (v : κ → EuclideanSpace ℝ ι) (s : Finset κ) (hli : LinearIndepOn ℝ v s) :
    IsClosed {y : EuclideanSpace ℝ ι |
      ∃ c : κ → ℝ, (∀ k, 0 ≤ c k) ∧ (∀ k ∉ s, c k = 0) ∧ ∑ k ∈ s, c k • v k = y} := by sorry

alias «FiniteLP».«simplicial_cone_isClosed» := ErdosPaperI.FiniteLP.simplicial_cone_isClosed

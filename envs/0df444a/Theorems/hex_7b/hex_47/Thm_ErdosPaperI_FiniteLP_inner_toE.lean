-- Prove2me | Theorems.hex_7b.hex_47.Thm_ErdosPaperI_FiniteLP_inner_toE
-- name    : ErdosPaperI.FiniteLP.inner_toE
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:42:42.993415+00:00
-- url     : https://prove2.me/theorems/7b47dda1-bd44-5b6b-82b2-460c76a4fecc
-- title:
--   Finite LP: inner to E
-- statement:
--   The Finite LP construction uses the inner to E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/FiniteLPDuality.lean#L45-L48
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/FiniteLPDuality.lean#L45-L48

module
public import Mathlib
public import Definitions.hex_a5.hex_42.Def_ErdosPaperI_FiniteLPDuality
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators InnerProductSpace
open Finset
open FiniteLP

theorem ErdosPaperI.FiniteLP.inner_toE {ι : Type*} [Fintype ι] (f : ι → ℝ) (y : EuclideanSpace ℝ ι) :
    (inner ℝ (toE f) y) = ∑ i, f i * y i := by sorry

alias «FiniteLP».«inner_toE» := ErdosPaperI.FiniteLP.inner_toE

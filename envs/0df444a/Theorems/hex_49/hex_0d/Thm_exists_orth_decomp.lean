-- Prove2me | Theorems.hex_49.hex_0d.Thm_exists_orth_decomp
-- name    : exists_orth_decomp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T15:27:37.339156+00:00
-- url     : https://prove2.me/theorems/490dcf62-a9f6-5f66-8279-efa6e1f06d17
-- title:
--   exists orth decomp: exists orth decomp
-- statement:
--   Orthogonal decomposition `x = x₀ + x₁`, `x₀ ∈ K`, `x₁ ∈ Kᗮ`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L5623-L5626
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L5623-L5626

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Set Metric Filter Topology Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
omit [CompleteSpace E]

theorem exists_orth_decomp (K : Submodule ℂ E) [K.HasOrthogonalProjection] (x : E) :
    ∃ x₀ ∈ K, ∃ x₁ ∈ Kᗮ, x = x₀ + x₁ := by sorry

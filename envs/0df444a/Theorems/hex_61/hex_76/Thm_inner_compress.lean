-- Prove2me | Theorems.hex_61.hex_76.Thm_inner_compress
-- name    : inner_compress
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:17:43.191185+00:00
-- url     : https://prove2.me/theorems/61761071-4154-572c-ac32-824facba0e0d
-- title:
--   inner compress: inner compress
-- statement:
--   The inner compress construction uses the inner compress property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L3228-L3232
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L3228-L3232

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Set Metric Filter Topology Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (K : Submodule ℂ E) [FiniteDimensional ℂ K]

theorem inner_compress (A : E →L[ℂ] E) (y z : K) :
    ⟪y, compress K A z⟫_ℂ = ⟪(y : E), A z⟫_ℂ := by sorry

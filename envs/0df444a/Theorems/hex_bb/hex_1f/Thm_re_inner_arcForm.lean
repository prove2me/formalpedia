-- Prove2me | Theorems.hex_bb.hex_1f.Thm_re_inner_arcForm
-- name    : re_inner_arcForm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:23:47.851034+00:00
-- url     : https://prove2.me/theorems/bb1f8399-f7d3-535f-b8d9-9cd105c670e4
-- title:
--   re inner arc Form: re inner arc Form
-- statement:
--   The re inner arc Form construction uses the re inner arc Form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L8535-L8553
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L8535-L8553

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

theorem re_inner_arcForm {U : E →L[ℂ] E} (hU : U ∈ unitary (E →L[ℂ] E)) (c : ℝ) (y : E) :
    RCLike.re ⟪y, arcForm U c y⟫_ℂ = c * ‖y - U y‖ ^ 2 - 2 * (⟪y, U y⟫_ℂ).im := by sorry

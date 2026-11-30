-- Prove2me | Theorems.hex_49.hex_33.Thm_summable_picardTerm
-- name    : summable_picardTerm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T15:52:26.867288+00:00
-- url     : https://prove2.me/theorems/4933e381-5c9d-5653-afb9-3267dd59ed96
-- title:
--   summable picard Term: summable picard Term
-- statement:
--   The summable picard Term construction uses the summable picard Term property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L523-L528
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L523-L528

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Filter Topology intervalIntegral
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
variable [CompleteSpace 𝔸]

theorem summable_picardTerm {C : ℝ → 𝔸} {M : ℝ} (hM : ∀ t, ‖C t‖ ≤ M)
    (t : ℝ) : Summable fun n => picardTerm C n t := by sorry

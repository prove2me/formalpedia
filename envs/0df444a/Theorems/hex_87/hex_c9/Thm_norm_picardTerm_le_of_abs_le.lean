-- Prove2me | Theorems.hex_87.hex_c9.Thm_norm_picardTerm_le_of_abs_le
-- name    : norm_picardTerm_le_of_abs_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:45:35.173504+00:00
-- url     : https://prove2.me/theorems/87c9656d-aeb0-5c69-a6b1-6a23bac726bc
-- title:
--   norm picard Term le of abs le: norm picard Term le of abs le
-- statement:
--   The norm picard Term le of abs le construction uses the norm picard Term le of abs le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L509-L516
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L509-L516

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Filter Topology intervalIntegral
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

theorem norm_picardTerm_le_of_abs_le {C : ℝ → 𝔸} {M : ℝ}
    (hM : ∀ t, ‖C t‖ ≤ M) {T : ℝ} (n : ℕ) {t : ℝ} (ht : |t| ≤ T) :
    ‖picardTerm C n t‖ ≤ ‖(1 : 𝔸)‖ * ((M * T) ^ n / n.factorial) := by sorry

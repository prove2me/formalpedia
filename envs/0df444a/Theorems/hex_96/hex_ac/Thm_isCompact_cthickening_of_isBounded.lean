-- Prove2me | Theorems.hex_96.hex_ac.Thm_isCompact_cthickening_of_isBounded
-- name    : isCompact_cthickening_of_isBounded
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:04:46.496437+00:00
-- url     : https://prove2.me/theorems/96ac9f31-debf-56bc-b80b-aef3362e48cf
-- title:
--   is Compact cthickening of is Bounded: is Compact cthickening of is Bounded
-- statement:
--   The is Compact cthickening of is Bounded construction uses the is Compact cthickening of is Bounded property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L4538-L4540
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L4538-L4540

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate FourierTransform Convolution ContDiff
open MeasureTheory Set Real Metric Complex Filter Topology

theorem isCompact_cthickening_of_isBounded {B : Set ℂ} (hBb : Bornology.IsBounded B) (δ : ℝ) :
    IsCompact (cthickening δ B) := by sorry

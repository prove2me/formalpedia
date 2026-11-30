-- Prove2me | Theorems.hex_ae.hex_61.Thm_lintegral_enorm_sq_lt_top
-- name    : lintegral_enorm_sq_lt_top
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:33:19.839423+00:00
-- url     : https://prove2.me/theorems/ae61d71c-08c3-5fa9-b66a-573aa1aed503
-- title:
--   lintegral enorm sq lt top: lintegral enorm sq lt top
-- statement:
--   The lintegral enorm sq lt top construction uses the lintegral enorm sq lt top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L3442-L3447
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L3442-L3447

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate ENNReal
open MeasureTheory Set Real Metric Complex Filter Topology

theorem lintegral_enorm_sq_lt_top {E : Type*} [NormedAddCommGroup E] {f : ℂ → E}
    (hf : MemLp f 2) : ∫⁻ z, ‖f z‖ₑ ^ 2 < ∞ := by sorry

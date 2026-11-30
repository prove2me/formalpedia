-- Prove2me | Theorems.hex_88.hex_03.Thm_herglotzPhase_apply
-- name    : herglotzPhase_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T16:57:38.939212+00:00
-- url     : https://prove2.me/theorems/8803b676-0151-5b05-b07d-6c80dc575dd1
-- title:
--   herglotz Phase apply: herglotz Phase apply
-- statement:
--   The herglotz Phase apply construction uses the herglotz Phase apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L8944-L8947
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L8944-L8947

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Complex

theorem herglotzPhase_apply (k : ℝ) (w : ℂ) :
    herglotzPhase k w = (-(I * k / 2)) • (w • (fourier (-1) : CircFun) +
      conj w • (fourier 1 : CircFun)) := by sorry

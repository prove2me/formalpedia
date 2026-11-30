-- Prove2me | Theorems.hex_ae.hex_e0.Thm_herglotzVec_sum
-- name    : herglotzVec_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:36:37.173152+00:00
-- url     : https://prove2.me/theorems/aee091d3-47a6-511f-afc7-8be0b254ff01
-- title:
--   herglotz Vec sum: herglotz Vec sum
-- statement:
--   The herglotz Vec sum construction uses the herglotz Vec sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L9028-L9030
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L9028-L9030

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Complex

theorem herglotzVec_sum {m : ℕ} (k : ℝ) (a : Fin m → CircFun) (c : Fin m → ℂ) (z : ℂ) :
    herglotzVec k (∑ i, c i • a i) z = ∑ i, c i • herglotzVec k (a i) z := by sorry

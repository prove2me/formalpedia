-- Prove2me | Theorems.hex_b2.hex_f5.Thm_herglotzDir_sum
-- name    : herglotzDir_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:05:28.149985+00:00
-- url     : https://prove2.me/theorems/b2f56a1c-43ee-57a1-905b-d785f5f58a66
-- title:
--   herglotz Dir sum: herglotz Dir sum
-- statement:
--   The herglotz Dir sum construction uses the herglotz Dir sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L2150-L2152
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L2150-L2152

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology

theorem herglotzDir_sum {m : ℕ} (k : ℝ) (a : Fin m → CircFun) (c : Fin m → ℂ) (z : ℂ) :
    herglotzDir k (∑ i, c i • a i) z = ∑ i, c i • herglotzDir k (a i) z := by sorry

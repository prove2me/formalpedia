-- Prove2me | Theorems.hex_ac.hex_c4.Thm_conj_mul_close
-- name    : conj_mul_close
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:38:08.896497+00:00
-- url     : https://prove2.me/theorems/acc4d7b3-ef3d-5f45-ba2c-7a0318c402fd
-- title:
--   conj mul close: conj mul close
-- statement:
--   The conj mul close construction uses the conj mul close property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L2460-L2478
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L2460-L2478

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology

theorem conj_mul_close {x x' y y' : ℂ} {B ε : ℝ} (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B)
    (hx' : ‖x' - x‖ ≤ ε) (hy' : ‖y' - y‖ ≤ ε) (hε1 : ε ≤ 1) :
    ‖conj x' * y' - conj x * y‖ ≤ (2 * B + 1) * ε := by sorry

-- Prove2me | Theorems.hex_8b.hex_20.Thm_fourier_coe_two_pi
-- name    : fourier_coe_two_pi
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T17:03:31.771629+00:00
-- url     : https://prove2.me/theorems/8b208905-19f0-5598-a503-41c6ab877648
-- title:
--   fourier coe two pi: fourier coe two pi
-- statement:
--   The fourier coe two pi construction uses the fourier coe two pi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L1882-L1889
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L1882-L1889

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology

theorem fourier_coe_two_pi (n : ℤ) (x : ℝ) :
    fourier n (x : AddCircle (2 * π)) = cexp (n * x * I) := by sorry

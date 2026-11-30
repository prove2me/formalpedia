-- Prove2me | Theorems.hex_59.hex_71.Thm_herglotzWave_sum
-- name    : herglotzWave_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:36:00.860826+00:00
-- url     : https://prove2.me/theorems/597141e9-1bbb-5029-818f-2c79f20ec875
-- title:
--   herglotz Wave sum: herglotz Wave sum
-- statement:
--   The herglotz Wave sum construction uses the herglotz Wave sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L2154-L2156
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L2154-L2156

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology

theorem herglotzWave_sum {m : ℕ} (k : ℝ) (a : Fin m → CircFun) (c : Fin m → ℂ) (z : ℂ) :
    herglotzWave k (∑ i, c i • a i) z = ∑ i, c i * herglotzWave k (a i) z := by sorry

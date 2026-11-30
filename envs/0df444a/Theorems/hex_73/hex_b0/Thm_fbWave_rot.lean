-- Prove2me | Theorems.hex_73.hex_b0.Thm_fbWave_rot
-- name    : fbWave_rot
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:29:57.98036+00:00
-- url     : https://prove2.me/theorems/73b05b22-ac63-5c35-a8ba-95c54b8c4380
-- title:
--   fb Wave rot: fb Wave rot
-- statement:
--   The fb Wave rot construction uses the fb Wave rot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L1922-L1937
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L1922-L1937

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology

theorem fbWave_rot (k : ℝ) (n : ℤ) (z : ℂ) (θ : ℝ) :
    fbWave k n (cexp (θ * I) * z) = cexp (n * θ * I) * fbWave k n z := by sorry

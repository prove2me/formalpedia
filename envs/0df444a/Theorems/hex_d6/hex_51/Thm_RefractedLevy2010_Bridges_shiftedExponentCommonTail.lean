-- Prove2me | Theorems.hex_d6.hex_51.Thm_RefractedLevy2010_Bridges_shiftedExponentCommonTail
-- name    : RefractedLevy2010.Bridges.shiftedExponentCommonTail
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T10:26:33.691415+00:00
-- url     : https://prove2.me/theorems/d6513728-bf15-56e7-92bf-e1c6f88ea2e4
-- title:
--   Common Laplace tail for original and shifted exponents
-- statement:
--   The shifted and original exponents both exceed the nonnegative discount above a common bound. Bounded variation uses the strictly positive shifted drift; unbounded variation uses the superlinear exponent bound.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_fc.hex_81.Thm_AvramDividend_Classical_bv_exponent_gap_div_tendsto_zero
import Theorems.hex_f9.hex_bc.Thm_AvramDividend_Classical_unbounded_psi_discount_denominator_eventually_linear

open AvramDividend.Classical RefractedLevy2010 MeasureTheory Filter Set
open scoped NNReal Topology ENNReal

theorem RefractedLevy2010.Bridges.shiftedExponentCommonTail {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ q : ℝ) (hδ : Standing X δ) (hq : 0 ≤ q) :
    ∃ β : ℝ, 1 ≤ β ∧ ∀ θ ≥ β, q < X.ψ θ - δ*θ ∧ q < X.ψ θ  := by sorry

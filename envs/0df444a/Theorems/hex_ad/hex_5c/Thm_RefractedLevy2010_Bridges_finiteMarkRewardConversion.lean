-- Prove2me | Theorems.hex_ad.hex_5c.Thm_RefractedLevy2010_Bridges_finiteMarkRewardConversion
-- name    : RefractedLevy2010.Bridges.finiteMarkRewardConversion
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T11:52:41.214669+00:00
-- url     : https://prove2.me/theorems/ad5c971b-25f6-51da-9f1a-a1410f49b521
-- title:
--   Convert the finite nonnegative marked occupation identity to real integrals
-- statement:
--   The mark integral is finite at every strictly positive pre-state. Ignore the singleton zero, and use finiteness of the nonnegative expectation to pass to real occupation integrals.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure

open MeasureTheory ProbabilityTheory Set Filter RefractedLevy2010
open scoped ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.finiteMarkRewardConversion (ν : Measure ℝ) [SFinite ν] (hν : IsLevyMeasure ν)
    (a : ℝ) (d f g : ℝ → ℝ) (hdm : Measurable d) (hd : ∀ᵐ y ∂volume, 0 ≤ d y)
    (hd0 : ∀ y ∉ Icc (0 : ℝ) a, d y = 0)
    (hf : Measurable f) (hg : Measurable g)
    (hfg : ∀ y, 0 ≤ f y ∧ 0 ≤ g y)
    (M : ℝ) (hM : ∀ y, f y ≤ M ∧ g y ≤ M) :
    let F (y : ℝ) := (∫ z in Iio (-y), f (y+z)*g y ∂ν) * d y
    let H (y : ℝ) := ENNReal.ofReal (d y) *
      (∫⁻ z in Iio (0 : ℝ), if y+z < 0 then ENNReal.ofReal (f (y+z)*g y) else 0 ∂ν)
    (∀ᵐ y ∂volume, ENNReal.ofReal (F y) = H y) ∧
      Measurable F ∧ (∀ᵐ y ∂volume, 0 ≤ F y) ∧
      ((∫⁻ y, H y) < ⊤ → (∫⁻ y, H y) = ENNReal.ofReal (∫ y in Icc (0 : ℝ) a, F y))  := by sorry

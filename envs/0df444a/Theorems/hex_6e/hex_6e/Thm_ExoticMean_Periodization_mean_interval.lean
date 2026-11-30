-- Prove2me | Theorems.hex_6e.hex_6e.Thm_ExoticMean_Periodization_mean_interval
-- name    : ExoticMean.Periodization.mean_interval
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:06:35.867694+00:00
-- url     : https://prove2.me/theorems/6e6e2b52-5005-521c-ac1e-4e14c46fe59d
-- title:
--   Periodization: mean interval
-- statement:
--   Interval calibration `J(1_{(a,b]}) = b - a` (equation `eq:J-intervals`), where
--   `J = m ∘ P`. The function `q(t) = J(1_{(0,t]})` is additive and monotone with `q(1) = 1`;
--   squeezing between integers gives `q(t) = t`.
--
--   Source: https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Examples/Periodization.lean#L312-L376
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Examples/Periodization.lean#L312-L376

module
public import Definitions.hex_bc.hex_2b.Def_ALCS_Examples_ExoticMean
public import Definitions.hex_1f.hex_c7.Def_ALCS_Examples_Periodization
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology BigOperators
open ExoticMean ExoticMean.Periodization

theorem ExoticMean.Periodization.mean_interval (m : LinftyPer →L[ℝ] ℝ) (hpos : Positive m.toLinearMap)
    (h1 : m one = 1) (hT : ∀ a f, m (translate a f) = m f)
    (a b : ℝ) (hab : a ≤ b) : m (periodize (interval a b 1)) = b - a := by sorry

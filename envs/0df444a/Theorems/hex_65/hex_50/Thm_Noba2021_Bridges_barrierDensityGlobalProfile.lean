-- Prove2me | Theorems.hex_65.hex_50.Thm_Noba2021_Bridges_barrierDensityGlobalProfile
-- name    : Noba2021.Bridges.barrierDensityGlobalProfile
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:00:09.082078+00:00
-- url     : https://prove2.me/theorems/6550527f-17df-56b5-a275-7cc790896547
-- title:
--   Interior density with two affine tails gives a global antitone primitive profile
-- statement:
--   Extend with the injection and dividend slopes and glue their primitive integrals.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Theorems.hex_4f.hex_53.Thm_Noba2021_Bridges_affineExteriorGlue
import Mathlib
open MeasureTheory Set Filter
set_option autoImplicit false

theorem Noba2021.Bridges.barrierDensityGlobalProfile (f g : ℝ → ℝ) (a β : ℝ) (ha : 0 ≤ a) (hβ : 1 ≤ β)
    (hg : Antitone g) (hB : ∀ x ≤ a, g x ∈ Icc 1 β)
    (hlo : ∀ x ≤ 0, f x = f 0+β*x) (hhi : ∀ x ≥ a, f x = f a+x-a)
    (hprim : ∀ x ∈ Icc 0 a, f x-f 0 = ∫ u in (0:ℝ)..x, g u) :
    ∃ d : ℝ → ℝ, Antitone d ∧ (∀ x, d x ∈ Icc 1 β) ∧
      (∀ x ≥ a, d x = 1) ∧ (∀ x ∈ Ioo 0 a, d x = g x) ∧
      (∀ x y, x ≤ y → f y-f x = ∫ u in x..y, d u) := by sorry

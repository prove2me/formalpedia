-- Prove2me | Theorems.hex_50.hex_11.Thm_AvramDividend_Classical_avram_a07_lsc_measurable_exhausted_rectangle_window
-- name    : AvramDividend.Classical.avram_a07_lsc_measurable_exhausted_rectangle_window
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T13:33:12.849168+00:00
-- url     : https://prove2.me/theorems/50112f78-b870-56e8-8c05-2f92cd367617
-- title:
--   Measurability of a random measure on an exhausted time-mark window
-- statement:
--   All measurable-set evaluations of the restriction of a measure-valued family to an increasing union of finite time-mark rectangles are measurable in the original given sample-space sigma algebra. The proof needs only prefix count measurability up to each upper endpoint, so it applies both to the past and to future-path sigma algebras.
-- source:
--   Monotone class extension of actual rectangle counts to arbitrary measurable regions.

import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.MeasurableSpace.Prod
open MeasureTheory MeasurableSpace Set
open scoped ENNReal
noncomputable section

theorem AvramDividend.Classical.avram_a07_lsc_measurable_exhausted_rectangle_window {Ω : Type*} [MeasurableSpace Ω]
    (M : Ω → Measure (ℝ × ℝ)) (s : ℝ) (T : ℕ → ℝ)
    (B : ℕ → Set ℝ) (hB : ∀ n, MeasurableSet (B n))
    (hTmono : Monotone T) (hBmono : Monotone B)
    (hf : ∀ n ω, M ω (Ioc s (T n) ×ˢ B n) < ⊤)
    (hRect : ∀ n (u : ℝ), u ≤ T n → ∀ A : Set ℝ, MeasurableSet A →
      Measurable (fun ω => M ω (Ioc s u ×ˢ A))) :
    Measurable (fun ω => (M ω).restrict (⋃ n, Ioc s (T n) ×ˢ B n)) := by sorry

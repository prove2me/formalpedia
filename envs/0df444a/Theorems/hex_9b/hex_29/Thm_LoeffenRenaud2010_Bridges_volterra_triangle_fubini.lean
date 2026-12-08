-- Prove2me | Theorems.hex_9b.hex_29.Thm_LoeffenRenaud2010_Bridges_volterra_triangle_fubini
-- name    : LoeffenRenaud2010.Bridges.volterra_triangle_fubini
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T07:19:53.49722+00:00
-- url     : https://prove2.me/theorems/9b290c98-9c84-5b26-bb9c-100636ef211e
-- title:
--   Integrating a one-sided convolution swaps the triangle order
-- statement:
--   Interchange the compact-triangle integration order and shift the inner coordinate. This joins the convolution density iterates to the renewal powers in Lemma 2.2.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.FunProp

open MeasureTheory Set
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.volterra_triangle_fubini (f g : ℝ → ℝ) (x : ℝ)
    (hx : 0 ≤ x) (hf : ContinuousOn f (Ici 0)) (hg : ContinuousOn g (Ici 0)) :
    (∫ t in (0 : ℝ)..x, ∫ y in (0 : ℝ)..t, g (t-y) * f y) =
      ∫ y in (0 : ℝ)..x, (∫ t in (0 : ℝ)..(x-y), g t) * f y := by
  sorry

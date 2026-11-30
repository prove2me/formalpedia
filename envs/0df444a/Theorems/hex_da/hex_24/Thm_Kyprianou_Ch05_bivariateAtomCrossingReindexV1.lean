-- Prove2me | Theorems.hex_da.hex_24.Thm_Kyprianou_Ch05_bivariateAtomCrossingReindexV1
-- name    : Kyprianou.Ch05.bivariateAtomCrossingReindexV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T09:49:41.230558+00:00
-- url     : https://prove2.me/theorems/da24d0d2-8c0a-4832-a58a-6c7189cab843
-- title:
--   bivariateAtomCrossingReindexV1
-- statement:
--   A strictly crossing jump is unique for a monotone second coordinate. Reindex the weighted marked atomic sum by its crossing time using injectivity of active times and the two coordinate jump identities.
-- source:
--   Kyprianou (2006), Chapter 5, Exercise 5.4.

import Theorems.hex_a3.hex_4a.Thm_Kyprianou_Ch05_uniqueCrossingReindexENNRealV1
import Theorems.hex_4c.hex_a8.Thm_Kyprianou_Ch05_monotoneMarkedCrossingClockUniqueV1
open MeasureTheory ProbabilityTheory Filter Set Complex Topology Kyprianou.Ch05
open scoped NNReal ENNReal Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.bivariateAtomCrossingReindexV1
    {I : Type} (active : I → Prop) (s : I → ℝ) (z : I → ℝ × ℝ)
    (f g : NNReal → ℝ) (hm : Monotone g)
    (hinj : ∀ i j, active i → active j → s i = s j → i = j)
    (hmark : ∀ i, active i → 0 < s i →
      f (s i).toNNReal - Function.leftLim f (s i).toNNReal = (z i).1 ∧
      g (s i).toNNReal - Function.leftLim g (s i).toNNReal = (z i).2)
    (hex : ∀ t : NNReal, 0 < t → 0 < g t-Function.leftLim g t →
      ∃ i, active i ∧ s i = (t : ℝ))
    (η x : ℝ) (T S B A : Set ℝ) (hBp : B ⊆ Icc (0 : ℝ) x) :
    (∑' i : I, if active i then
      (if 0 < s i ∧ (z i).1 ∈ T ∧ Function.leftLim f (s i).toNNReal ∈ S ∧
        x-Function.leftLim g (s i).toNNReal ∈ B ∧
        Function.leftLim g (s i).toNNReal+(z i).2-x ∈ A ∧
        Function.leftLim g (s i).toNNReal ≤ x ∧
        x < Function.leftLim g (s i).toNNReal+(z i).2
      then ENNReal.ofReal (Real.exp (-η*s i)) else 0) else 0) =
    ∑' t : NNReal, if 0 < t ∧ g t > x ∧ Function.leftLim g t ∈ Icc (0 : ℝ) x ∧
      g t-x ∈ A ∧ x-Function.leftLim g t ∈ B ∧
      f t-Function.leftLim f t ∈ T ∧ Function.leftLim f t ∈ S
    then ENNReal.ofReal (Real.exp (-η*(t : ℝ))) else 0 := by sorry

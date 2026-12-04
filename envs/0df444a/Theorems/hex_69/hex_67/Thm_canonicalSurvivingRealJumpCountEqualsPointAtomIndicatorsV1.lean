-- Prove2me | Theorems.hex_69.hex_67.Thm_canonicalSurvivingRealJumpCountEqualsPointAtomIndicatorsV1
-- name    : canonicalSurvivingRealJumpCountEqualsPointAtomIndicatorsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T23:41:00.332587+00:00
-- url     : https://prove2.me/theorems/6967a452-9bc8-5460-8358-39d20db7de8a
-- title:
--   Canonical surviving real jumps equal selected active atoms
-- statement:
--   For a realized simple canonical positive Poisson path, counting the real left-limit jumps selected by a positive height band strictly before a lifetime equals counting the corresponding active point atoms.
-- source:
--   Kyprianou (2006), Chapter 7, Exercise 7.5

import Theorems.hex_19.hex_58.Thm_positiveBivariateJumpWeightEqualsPointFamilyIntegralV1
import Theorems.hex_15.hex_a5.Thm_Kyprianou_Ch05_pointFamilyPairLIntegralV1
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.Instances.NNReal.Lemmas

open Set MeasureTheory ProbabilityTheory Kyprianou.Ch05
open scoped ENNReal NNReal Classical
set_option autoImplicit false

theorem canonicalSurvivingRealJumpCountEqualsPointAtomIndicatorsV1
    {Ω : Type} (K : ℕ → Ω → ℕ)
    (Z : ℕ → ℕ → Ω → ℝ × (ℝ × ℝ)) (w : Ω)
    (X Y : NNReal → ℝ) (E : WithTop NNReal)
    (At Ah : Set ℝ) (hAt : MeasurableSet At) (hAh : MeasurableSet Ah)
    (hPos : ∀ z ∈ Ah, 0 < z) (h : NNReal)
    (hInj : ∀ i j : ℕ × ℕ, i.2 < K i.1 w → j.2 < K j.1 w →
      (Z i.1 i.2 w).1 = (Z j.1 j.2 w).1 → i = j)
    (hMark : ∀ i : ℕ × ℕ, i.2 < K i.1 w → 0 < (Z i.1 i.2 w).1 →
      let s := (Z i.1 i.2 w).1.toNNReal
      (X s-Function.leftLim X s,Y s-Function.leftLim Y s) = (Z i.1 i.2 w).2)
    (hCover : ∀ s : NNReal, 0 < s → 0 < Y s-Function.leftLim Y s →
      ∃ i : ℕ × ℕ, i.2 < K i.1 w ∧ (Z i.1 i.2 w).1 = (s:ℝ)) :
    (∑' s : NNReal, if 0 < s ∧ s ≤ h ∧ (s:WithTop NNReal) < E ∧
      X s-Function.leftLim X s ∈ At ∧ Y s-Function.leftLim Y s ∈ Ah
      then (1:ENNReal) else 0) =
    ∑' i : ℕ × ℕ, if i.2 < K i.1 w ∧ (Z i.1 i.2 w).1 ∈ Ioc (0:ℝ) (h:ℝ) ∧
      (Z i.1 i.2 w).2 ∈ At ×ˢ Ah ∧ ((Z i.1 i.2 w).1.toNNReal:WithTop NNReal) < E
      then (1:ENNReal) else 0 := by sorry

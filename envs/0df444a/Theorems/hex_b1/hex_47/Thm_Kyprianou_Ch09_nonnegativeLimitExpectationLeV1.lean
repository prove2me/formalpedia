-- Prove2me | Theorems.hex_b1.hex_47.Thm_Kyprianou_Ch09_nonnegativeLimitExpectationLeV1
-- name    : Kyprianou.Ch09.nonnegativeLimitExpectationLeV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T18:25:06.848821+00:00
-- url     : https://prove2.me/theorems/b14781df-601c-5c13-b681-b5866a7f7c6d
-- title:
--   Nonnegative almost-sure limits retain a uniform real expectation bound
-- statement:
--   A sequence of nonnegative integrable real variables with a uniform expectation bound has an integrable almost-sure limit with the same bound.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Filter Topology
open scoped ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch09.nonnegativeLimitExpectationLeV1 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (f : ℕ → Ω → ℝ) (g : Ω → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hi : ∀ n, Integrable (f n) P) (hn : ∀ n, 0 ≤ᵐ[P] f n)
    (hb : ∀ n, (∫ w, f n w ∂P) ≤ C)
    (hlim : ∀ᵐ w ∂P, Tendsto (fun n => f n w) atTop (𝓝 (g w))) :
    Integrable g P ∧ (∫ w, g w ∂P) ≤ C := by sorry

-- Prove2me | Theorems.hex_6d.hex_8d.Thm_Renaud2019_Parisian_Bridges_nestedAdaptedBandMask
-- name    : Renaud2019.Parisian.Bridges.nestedAdaptedBandMask
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T00:48:02.79671+00:00
-- url     : https://prove2.me/theorems/6d8d7461-fcd2-56bd-8b6e-f1346c88a784
-- title:
--   Jointly measurable nested band stopping sets
-- statement:
--   Checking the present reserve and each earlier rational observation yields a jointly measurable adapted cap event decreasing in time, when ordered one-sided limits hold. The order of the limits ensures any failure at a past irrational time is detected rationally.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.Probability.Process.Adapted
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Data.NNReal.Defs
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.nestedAdaptedBandMask {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}
    (U : ℝ≥0 → Ω → ℝ) (hU : Adapted 𝓕 U)
    (hUm : Measurable (Function.uncurry U)) (R : ℝ)
    (hleft : ∀ ω s, 0 < s → ∃ l ≥ U s ω, Tendsto (fun r => U r ω) (𝓝[<] s) (𝓝 l))
    (hright : ∀ ω s, ∃ l ≤ U s ω, Tendsto (fun r => U r ω) (𝓝[>] s) (𝓝 l)) :
    let r (a : ℚ) := (a : ℝ).toNNReal
    let B (s : ℝ≥0) : Set Ω := {ω | U s ω ∈ Icc (-R) R ∧
      ∀ a : ℚ, r a ≤ s → U (r a) ω ∈ Icc (-R) R}
    Antitone B ∧ (∀ s, MeasurableSet[𝓕 s] (B s)) ∧
      MeasurableSet {z : ℝ≥0 × Ω | z.2 ∈ B z.1} := by sorry

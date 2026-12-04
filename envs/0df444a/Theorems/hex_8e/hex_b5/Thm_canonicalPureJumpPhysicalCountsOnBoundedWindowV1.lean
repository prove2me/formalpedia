-- Prove2me | Theorems.hex_8e.hex_b5.Thm_canonicalPureJumpPhysicalCountsOnBoundedWindowV1
-- name    : canonicalPureJumpPhysicalCountsOnBoundedWindowV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T14:15:00.312356+00:00
-- url     : https://prove2.me/theorems/8eb54b8c-fb02-553b-83d3-0da86b1c6ad2
-- title:
--   Canonical pure-jump model with its intrinsic Poisson counts on a bounded window
-- statement:
--   For each bounded horizon, a canonical pure-jump Lévy process of the prescribed drift and Lévy measure admits a Poisson random measure whose counts simultaneously equal the actual path jump counts on every Borel region in a separated mark band and the positive bounded time window.
-- source:
--   Kyprianou (2006), Theorem 7.7 proof

import Theorems.hex_43.hex_6a.Thm_Kyprianou_Ch04_exercise45KLSCanonicalPhysicalWindowEqV1
import Theorems.hex_82.hex_8b.Thm_Kyprianou_Ch04_exercise45KLSCanonicalUniformDriverV1
open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch04 LevyStochCalc.Poisson
open scoped NNReal ENNReal
set_option autoImplicit false
set_option linter.style.haveILetI false

theorem canonicalPureJumpPhysicalCountsOnBoundedWindowV1
    (b : ℝ) (ν : Measure ℝ) (hν : IsLevyMeasure ν) [SigmaFinite ν] (T : NNReal) :
    ∃ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∃ (P : Measure Ω) (hP : IsProbabilityMeasure P),
        letI : IsProbabilityMeasure P := hP
        ∃ (N : PoissonRandomMeasure.{0,0,0} P ν) (Z : NNReal → Ω → ℝ),
          IsLevyProcess Z P ∧
          (∀ t : NNReal, ∀ ξ : ℝ, charFun (P.map (Z t)) ξ =
            Complex.exp (((t : ℝ) : ℂ) * Kyprianou.Ch01.levyTripleExponent ⟨b,0,ν,hν⟩ ξ)) ∧
          ∀ᵐ w ∂P, ∀ B : Set ℝ, MeasurableSet B →
            (∃ a : ℝ, 0 < a ∧ B ⊆ {x : ℝ | a < |x|}) →
            ∀ C : Set (ℝ × ℝ), MeasurableSet C →
              C ⊆ Ioc (0 : ℝ) (T : ℝ) ×ˢ B →
              pathJumpMeasure Z (fun t v => Function.leftLim (fun u => Z u v) t) w C = N.N w C := by sorry

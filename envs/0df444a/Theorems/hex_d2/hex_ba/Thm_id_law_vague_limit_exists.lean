-- Prove2me | Theorems.hex_d2.hex_ba.Thm_id_law_vague_limit_exists
-- name    : id_law_vague_limit_exists
-- status  : Open
-- author  : @pageman
-- created : 2026-12-07T11:24:00.322901+00:00
-- url     : https://prove2.me/theorems/d2ba3d5b-3316-599e-a6c8-c94dbef873d8
-- title:
--   Vague limit of rescaled convolution roots exists (explicit subsequence)
-- statement:
--   Let $\mu$ be an infinitely divisible probability measure on $\mathbb{R}_{\ge 0}$ with a root sequence $(\mu_n)$ of probability measures satisfying $\mu = \mu_n^{*n}$ for every $n \ge 1$. Then the rescaled roots $n \cdot \mu_n$ have a vague limit: there are a measure $\nu$ on $\mathbb{R}_{\ge 0}$ with $\nu(\{0\}) = 0$ and a strictly monotone subsequence $\varphi$ such that for every continuous compactly supported $f : \mathbb{R}_{\ge 0} \to \mathbb{R}$ with $f(0) = 0$,
--
--   $$\int f\,d(\varphi(n) \cdot \mu_{\varphi(n)}) \to \int f\,d\nu.$$
--
--   The subsequence is carried explicitly: this node asserts existence of SOME subsequence and SOME limit. Independence of the limit from the subsequence is not claimed here; it follows later from the Laplace identification, which identifies the limit by the Laplace exponent $v$ and so removes the subsequence.
--
--   **Formalization Note** The convolution power is the StochLean recursion `Measure.iteratedConv`; $n \cdot \mu_n$ is the natural-number scalar multiple of the measure. The proof applies the vague toolkit to the array $n \mapsto n \cdot \mu_n$ with the mass bound from `id_law_vague_mass_bound`.
-- source:
--   Ch10 heaviest-first step 1, L1 scope SCOPE.md sections (d)/(e.3); Sato, Levy Processes and Infinitely Divisible Distributions, Theorem 21.5.

import Definitions.hex_15.hex_a5.Def_LeanLevy_Levy_InfiniteDivisible
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
open MeasureTheory MeasureTheory.Measure ENNReal
open Filter Topology
open scoped NNReal ENNReal

theorem id_law_vague_limit_exists
    (μ : Measure ℝ≥0) [IsProbabilityMeasure μ]
    (μₙ : ℕ → Measure ℝ≥0) (hμ : ∀ n, IsProbabilityMeasure (μₙ n))
    (hroot : ∀ n, 0 < n → μ = (μₙ n).iteratedConv n) :
    ∃ ν : Measure ℝ≥0, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ν {0} = 0 ∧
      ∀ f : ℝ≥0 → ℝ, Continuous f → HasCompactSupport f →
        (∀ z, z = 0 → f z = 0) →
        Tendsto (fun n => ∫ z, f z ∂((φ n) • μₙ (φ n))) atTop (𝓝 (∫ z, f z ∂ν)) := by sorry

-- Prove2me | Theorems.hex_86.hex_ce.Thm_id_law_vague_limit_away0
-- name    : id_law_vague_limit_away0
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-07T14:20:28.675631+00:00
-- url     : https://prove2.me/theorems/86ce12cc-1e3d-5c89-9bdd-3057f835af19
-- title:
--   Vague limit of rescaled convolution roots exists, away-from-0 test functions (explicit subsequence)
-- statement:
--   CORRECTED TWIN of id_law_vague_limit_exists (d2ba3d5b-3316-599e-a6c8-c94dbef873d8). Let $\mu$ be an infinitely divisible probability measure on $\mathbb{R}_{\ge 0}$ with a root sequence $(\mu_n)$ of probability measures satisfying $\mu = \mu_n^{*n}$ for every $n \ge 1$. Then the rescaled roots $n \cdot \mu_n$ have a vague limit on test functions supported away from 0: there are a measure $\nu$ on $\mathbb{R}_{\ge 0}$ with $\nu(\{0\}) = 0$ and a strictly monotone subsequence $\varphi$ such that for every continuous compactly supported $f : \mathbb{R}_{\ge 0} \to \mathbb{R}$ vanishing on some $[0,a)$ with $a>0$, $$\int f\,d(\varphi(n) \cdot \mu_{\varphi(n)}) \to \int f\,d\nu.$$ The published L1-4 carries the same too-strong inline test-function class as the published L1-3 (Continuous + HasCompactSupport + f(0)=0, no vanishing near 0); that class is FALSE for the general toolkit (countermodel nu_n = sum_{k=1}^n 2^k delta_{2^{-k}} in block-b-resumed/falsify_l13.py: the mass bound holds on every [a,b] with a>0, yet int f d nu_n = n for f(z)=z cut off). For the specific rescaled-root array the published L1-4 may still be true, but its proof needs the near-0 part, which is the drift extraction (L1-6). This twin is proved by applying the proved twin toolkit id_law_vague_toolkit_away0 to the array n -> n . mu_n with the mass bound from id_law_vague_mass_bound. The subsequence is carried explicitly: this node asserts existence of SOME subsequence and SOME limit. Independence of the limit from the subsequence is not claimed here; it follows later from the Laplace identification (L1-5), which identifies the limit by the Laplace exponent v and so removes the subsequence. **Formalization Note** The convolution power is the StochLean recursion Measure.iteratedConv; n . mu_n is the natural-number scalar multiple of the measure.
-- source:
--   Ch10 heaviest-first step 1, L1 scope SCOPE.md sections (d)/(e.3); Sato, Levy Processes and Infinitely Divisible Distributions, Theorem 21.5. Twin of id_law_vague_limit_exists, corrected after the L1-3 falsify-first countermodel (see block-b-resumed/falsify_l13.py).

import Definitions.hex_15.hex_a5.Def_LeanLevy_Levy_InfiniteDivisible
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
open MeasureTheory MeasureTheory.Measure ENNReal
open Filter Topology
open scoped NNReal ENNReal

theorem id_law_vague_limit_away0
    (μ : Measure ℝ≥0) [IsProbabilityMeasure μ]
    (μₙ : ℕ → Measure ℝ≥0) (hμ : ∀ n, IsProbabilityMeasure (μₙ n))
    (hroot : ∀ n, 0 < n → μ = (μₙ n).iteratedConv n) :
    ∃ ν : Measure ℝ≥0, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ν {0} = 0 ∧
      ∀ f : ℝ≥0 → ℝ, Continuous f → HasCompactSupport f →
        (∃ a : ℝ≥0, 0 < a ∧ ∀ z, z < a → f z = 0) →
        Tendsto (fun n => ∫ z, f z ∂((φ n) • μₙ (φ n))) atTop (𝓝 (∫ z, f z ∂ν)) := by sorry

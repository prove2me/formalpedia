-- Prove2me | Theorems.hex_da.hex_d2.Thm_id_law_vague_toolkit_away0
-- name    : id_law_vague_toolkit_away0
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-07T12:58:02.100089+00:00
-- url     : https://prove2.me/theorems/dad24592-4eef-54b3-bed3-61c28d97871c
-- title:
--   Vague compactness toolkit, corrected twin: test functions supported away from 0
-- statement:
--   CORRECTED TWIN of id_law_vague_toolkit (5949b71f-078d-5b64-8bde-fca834ea8e3c), which is FALSE as published: with nu_n = sum_{k=1}^n 2^k delta_{2^{-k}} the mass bound holds on every [a,b] with a>0 (nu_n([a,b]) <= 4/a), yet for f(z)=z on [0,1] cut off after 2 (continuous, compactly supported, f(0)=0) one has int f d nu_n = n -> infinity along every subsequence, so no limit nu exists. The defect is that the published test-function class lets supports touch 0 while the mass bound controls mass only away from 0. This twin restricts to the standard vague-convergence class on (0, infinity): test functions vanishing on some [0,a) with a>0. Then there are a measure nu on R>=0 with nu({0})=0 and a strictly monotone subsequence phi such that nu_{phi(n)} converges vaguely to nu: for every continuous compactly supported f vanishing near 0, int f d nu_{phi(n)} -> int f d nu. This is the vague-compactness toolkit for the triangular-array proof of the law-level Levy-Khintchine formula (Sato, Theorem 21.5): on each compact K_m=[1/m,m] the restricted measures have uniformly bounded mass, so normalising them to probability measures and using metrizability of ProbabilityMeasure in the weak topology (Levy-Prokhorov) gives a weakly convergent subsequence per K_m; diagonalising over m and glueing gives nu on (0, infinity), extended by 0 at 0. The near-0 part of the full f(0)=0 class is NOT claimed here; for the rescaled-root array it is the drift-extraction step (L1-6) that supplies it, so a later L1-4 proof must route through this twin plus L1-6.
-- source:
--   Ch10 heaviest-first step 1, L1 scope SCOPE.md sections (d)/(e.3); Sato, Levy Processes and Infinitely Divisible Distributions, Theorem 21.5. Twin of id_law_vague_toolkit, corrected after a falsify-first countermodel (see block-b-resumed/falsify_l13.py).

import Definitions.hex_15.hex_a5.Def_LeanLevy_Levy_InfiniteDivisible
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
open MeasureTheory MeasureTheory.Measure ENNReal
open Filter Topology
open scoped NNReal ENNReal

theorem id_law_vague_toolkit_away0
    (νₙ : ℕ → Measure ℝ≥0)
    (hbound : ∀ a : ℝ≥0, 0 < a → ∀ b : ℝ≥0, a ≤ b →
      ∃ C : ℝ≥0, ∀ n, (νₙ n) (Set.Icc a b) ≤ C) :
    ∃ ν : Measure ℝ≥0, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ν {0} = 0 ∧
      ∀ f : ℝ≥0 → ℝ, Continuous f → HasCompactSupport f →
        (∃ a : ℝ≥0, 0 < a ∧ ∀ z, z < a → f z = 0) →
        Tendsto (fun n => ∫ z, f z ∂(νₙ (φ n))) atTop (𝓝 (∫ z, f z ∂ν)) := by sorry

-- Prove2me | Theorems.hex_59.hex_49.Thm_id_law_vague_toolkit
-- name    : id_law_vague_toolkit
-- status  : Open
-- author  : @pageman
-- created : 2026-12-07T11:23:52.668268+00:00
-- url     : https://prove2.me/theorems/5949b71f-078d-5b64-8bde-fca834ea8e3c
-- title:
--   Vague compactness toolkit: diagonal extraction from uniform mass bounds
-- statement:
--   Let $(\nu_n)$ be a sequence of measures on $\mathbb{R}_{\ge 0}$ with uniformly bounded mass on every compact interval away from $0$: for all $0 < a \le b$ there is $C \ge 0$ with $\nu_n([a, b]) \le C$ for every $n$. Then there are a measure $\nu$ on $\mathbb{R}_{\ge 0}$ with $\nu(\{0\}) = 0$ and a strictly monotone subsequence $\varphi$ such that $\nu_{\varphi(n)}$ converges vaguely to $\nu$ along $\varphi$: for every continuous compactly supported $f : \mathbb{R}_{\ge 0} \to \mathbb{R}$ with $f(0) = 0$,
--
--   $$\int f\,d\nu_{\varphi(n)} \to \int f\,d\nu.$$
--
--   This is the vague-compactness toolkit for the triangular-array proof of the law-level L\u00e9vy--Khintchine formula (Sato, Theorem 21.5): on each compact $K_m = [1/m, m]$ the restricted measures have uniformly bounded mass, so a diagonal extraction gives a weak limit on each $K_m$, and the limits glue to one measure on $(0, \infty)$, extended by $0$ at $0$.
--
--   **Formalization Note** Vague convergence is spelled out inline in the conclusion (convergence of Bochner integrals against compactly supported continuous test functions vanishing at $0$); there is no separate definition name. The mass-bound hypothesis is in exactly the form of the proved lemma `id_law_vague_mass_bound`.
-- source:
--   Ch10 heaviest-first step 1, L1 scope SCOPE.md sections (d)/(e.3); Sato, Levy Processes and Infinitely Divisible Distributions, Theorem 21.5.

import Definitions.hex_15.hex_a5.Def_LeanLevy_Levy_InfiniteDivisible
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
open MeasureTheory MeasureTheory.Measure ENNReal
open Filter Topology
open scoped NNReal ENNReal

theorem id_law_vague_toolkit
    (νₙ : ℕ → Measure ℝ≥0)
    (hbound : ∀ a : ℝ≥0, 0 < a → ∀ b : ℝ≥0, a ≤ b →
      ∃ C : ℝ≥0, ∀ n, (νₙ n) (Set.Icc a b) ≤ C) :
    ∃ ν : Measure ℝ≥0, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ν {0} = 0 ∧
      ∀ f : ℝ≥0 → ℝ, Continuous f → HasCompactSupport f →
        (∀ z, z = 0 → f z = 0) →
        Tendsto (fun n => ∫ z, f z ∂(νₙ (φ n))) atTop (𝓝 (∫ z, f z ∂ν)) := by sorry

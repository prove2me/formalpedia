-- Prove2me | Theorems.hex_d4.hex_ab.Thm_NullConeCap_gaussian_cycle_test
-- name    : NullConeCap.gaussian_cycle_test
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-28T09:23:23.925567+00:00
-- url     : https://prove2.me/theorems/d4ab190e-3269-5a5a-9e09-478463cbae1c
-- title:
--   Gaussian-weighted complete-cycle signed cut divergence
-- statement:
--   Let the cycle set be infinite, $K\geq0$, $\sigma>0$, and $\delta>0$. For $s\in[0,S]$ write $w(s)=e^{-s}\exp(-(s-b)^2/(2\sigma^2))$ and set $\lambda=\exp(-S-(S+|b|)^2/(2\sigma^2))$. There exist a bin width $h>0$ and a positive integer $r$ with the following property. For each cycle $c$ and $j<r$, take a spectral probability measure $\mu_{c,j}$ on $[0,S]$. If every nonempty finite cycle cut $P$ has response $R_P$ satisfying
--
--   $$
--   |R_P|\leq K\sqrt{h^2+S^2/(r\lambda)},
--   $$
--
--   then
--
--   $$
--   \left(\sum_{c\in P}\sum_{j<r}\int w(s)\,d\mu_{c,j}(s)\right)(R_P-\delta/2)\longrightarrow-\infty
--   $$
--
--   along the directed finite cuts. The same width and cycle size work for every such family of measures and responses.
-- source:
--   Original Prove2Me complete-cycle result motivated by Venkatesa Chandrasekaran, An algebraic quantization of gravity from the null cone, Eq. (5.32), https://arxiv.org/html/2611.34924v1#S5.E32.

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
open Filter MeasureTheory
open scoped Topology

theorem NullConeCap.gaussian_cycle_test (Cycle : Type*) [Infinite Cycle] {K S b σ δ : ℝ}
    (hK : 0 ≤ K) (hσ : 0 < σ) (hδ : 0 < δ) :
    let lower : ℝ := Real.exp (-S - (S + |b|) ^ 2 / (2 * σ ^ 2))
    let weight : Set.Icc (0 : ℝ) S → ℝ := fun s =>
      Real.exp (-s.1) * Real.exp (-((s.1 - b) ^ 2 / (2 * σ ^ 2)))
    ∃ width : ℝ, 0 < width ∧ ∃ r : ℕ, 0 < r ∧
      ∀ (μ : Cycle → Fin r → Measure (Set.Icc (0 : ℝ) S)),
        (∀ c j, IsProbabilityMeasure (μ c j)) → ∀ (response : Finset Cycle → ℝ),
        (∀ P, P.Nonempty → |response P| ≤ K * Real.sqrt
          (width ^ 2 + S ^ 2 / (r * lower))) →
        Tendsto (fun P => (∑ c ∈ P, ∑ j, ∫ s, weight s ∂(μ c j)) *
          (response P - δ / 2)) atTop atBot := by sorry

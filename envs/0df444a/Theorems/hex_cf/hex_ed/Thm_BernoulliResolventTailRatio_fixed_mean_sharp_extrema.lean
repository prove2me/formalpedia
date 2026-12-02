-- Prove2me | Theorems.hex_cf.hex_ed.Thm_BernoulliResolventTailRatio_fixed_mean_sharp_extrema
-- name    : BernoulliResolventTailRatio.fixed_mean_sharp_extrema
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-02T16:31:49.647219+00:00
-- url     : https://prove2.me/theorems/cfedc34a-0310-59cb-afb9-25b33b11f1a2
-- title:
--   Sharp fixed-mean bounds for the Bernoulli reciprocal-kernel tail ratio
-- statement:
--   Let $C\ge 0$ have a probability law with finite mean $m$. Write $a(c)=(1+c)^{-1}$, $b(c)=\int_0^1(1+tc)^{-1}\,dt$ and $R=\mathbb E[b(C)]/\mathbb E[a(C)]$.
--
--   1. If $C\le u$ almost surely and $u>0$, put $q=m/u$. The sharp bounds are
--
--   $$\frac{1-q+q b(u)}{1-q+q a(u)}\ \le R\ \le\frac{b(m)}{a(m)}.$$
--
--   The lower endpoint is attained exactly by laws supported on $\{0,u\}$, with mass $q$ at $u$; the upper endpoint is attained exactly by $C=m$ almost surely. When $u=0$ the only law is $C=0$ and both values are one.
--
--   2. With no support bound, the same upper bound holds. The infimum is one. It is attained when $m=0$ and is strict for every law with positive mean. For each $m>0$ and $\varepsilon>0$ a probability law with mean $m$ has $1<R<1+\varepsilon$.
--
--   This gives the complete range endpoints for the reciprocal-kernel ratio under a first-moment constraint.
-- source:
--   Self-contained fixed-mean reciprocal-kernel extremum: bounded-support and unrestricted assertions (1)–(2) in this entry.

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
open MeasureTheory Set Filter
open scoped NNReal

theorem BernoulliResolventTailRatio.fixed_mean_sharp_extrema :
  let kernel := fun (t : ℝ) (c : ℝ≥0) => 1/(1+t*(c:ℝ))
  let a := kernel 1
  let b := fun c => ∫ t in (0:ℝ)..1,kernel t c
  let R := fun μ : Measure ℝ≥0 => (∫ c,b c ∂μ)/(∫ c,a c ∂μ)
  let good := fun (m : ℝ≥0) (μ : Measure ℝ≥0) => IsProbabilityMeasure μ ∧
    Integrable (fun c : ℝ≥0 => (c:ℝ)) μ ∧ (∫ c : ℝ≥0,(c:ℝ) ∂μ)=m
  let endpoint := fun (u : ℝ≥0) (q : ℝ) => ((1-q)*1+q*b u)/((1-q)*1+q*a u)
  ∀ m : ℝ≥0,
    (∀ μ, good m μ →
      (R μ≤b m/a m ∧ (R μ=b m/a m ↔ ∀ᵐ c ∂μ,c=m)) ∧
      (1≤R μ ∧ (R μ=1 ↔ m=0)) ∧
      ∀ u : ℝ≥0, m≤u → (∀ᵐ c ∂μ,c≤u) →
        endpoint u ((m:ℝ)/u)≤R μ ∧ (R μ=endpoint u ((m:ℝ)/u) ↔ ∀ᵐ c ∂μ,c=0 ∨ c=u)) ∧
    (good m (Measure.dirac m) ∧ R (Measure.dirac m)=b m/a m) ∧
    (∀ u : ℝ≥0, m≤u →
      let q := (m:ℝ)/u
      let ν : Measure ℝ≥0 := ENNReal.ofReal (1-q) • Measure.dirac 0 + ENNReal.ofReal q • Measure.dirac u
      good m ν ∧ (∀ᵐ c ∂ν,c=0 ∨ c=u) ∧ R ν=endpoint u q) ∧
    (0<m → ∀ ε : ℝ,0<ε → ∃ μ,good m μ ∧ 1<R μ ∧ R μ<1+ε) := by sorry

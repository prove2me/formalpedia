-- Prove2me | Theorems.hex_b0.hex_eb.Thm_Chemotaxis_MinPersistenceAtoms_sliceMin_dini_of_argmin_bound
-- name    : Chemotaxis.MinPersistenceAtoms.sliceMin_dini_of_argmin_bound
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:45:32.397055+00:00
-- url     : https://prove2.me/theorems/b0eb4f46-2076-59e6-977a-37f9c4174d74
-- title:
--   Conditional Dini lower bound for the minimum over a space slice under a bound at minimizers
-- statement:
--   Let $a$, $b$ and $K$ be real numbers and let $F:\mathbb R\times\mathbb R\to\mathbb R$, written $F(r,y)$ with time variable $r$ and space variable $y$. For $s,y\in\mathbb R$ let $F_r(s,y)$ denote the derivative of $r\mapsto F(r,y)$ at $s$, with the convention $F_r(s,y)=0$ where this derivative does not exist. Assume the following.
--
--   1. $F$ is continuous on $[a,b]\times[0,1]$.
--
--   2. For every $y\in[0,1]$ the map $r\mapsto F(r,y)$ is differentiable at every $s\in(a,b)$.
--
--   3. The function $(s,y)\mapsto F_r(s,y)$ is continuous on $[a,b]\times[0,1]$.
--
--   4. The function $m(t)=\inf_{y\in[0,1]}F(t,y)$ is continuous on $[a,b]$. By continuity of $F(t,\cdot)$ on the compact interval $[0,1]$ the infimum is attained, so $m(t)$ is the minimum.
--
--   5. At every minimizer the time derivative is bounded below in terms of the minimum value: for all $s\in[a,b]$ and all $y_*\in[0,1]$ with $F(s,y_*)=m(s)$,
--   $$
--   -K\,m(s)\le F_r(s,y_*).
--   $$
--
--   Then for every $x\in[a,b)$ and every real $r>K\,m(x)$ there exist points $z>x$ arbitrarily close to $x$ with
--   $$
--   \frac{m(x)-m(z)}{z-x}<r .
--   $$
--   Equivalently, $\liminf_{z\to x^{+}}\dfrac{m(x)-m(z)}{z-x}\le K\,m(x)$ for every $x\in[a,b)$, that is, the upper right Dini derivative of $m$ at $x$ is at least $-K\,m(x)$.
--
--   The result turns a one-sided inequality for the time derivative, assumed only at the points where each slice $F(t,\cdot)$ attains its minimum, into a lower bound for the upper right Dini derivative of the minimum function $m$ itself. Hence the rate at which the spatial minimum can decrease in forward time is controlled by $K\,m$.
-- source:
--   Chemotaxis/Paper2/IntervalDomainSliceMinDini.lean, lines 27-146, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Sequences

set_option maxSynthPendingDepth 3

open Set Filter Topology

theorem Chemotaxis.MinPersistenceAtoms.sliceMin_dini_of_argmin_bound
    {F : ℝ → ℝ → ℝ} {a b Kp : ℝ}
    (hF : ContinuousOn (Function.uncurry F)
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1))
    (hslice_cont : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      ContinuousOn (fun r => F r y) (Set.Icc a b))
    (hslice_diff : ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Ioo a b,
      HasDerivAt (fun r => F r y) (deriv (fun r => F r y) s) s)
    (hm_cont : ContinuousOn (fun t => sInf (F t '' Set.Icc (0 : ℝ) 1))
      (Set.Icc a b))
    (hdF_cont : ContinuousOn
      (Function.uncurry (fun s y => deriv (fun r => F r y) s))
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1))
    (hbound : ∀ s ∈ Set.Icc a b, ∀ xs ∈ Set.Icc (0 : ℝ) 1,
      F s xs = sInf (F s '' Set.Icc (0 : ℝ) 1) →
      -Kp * sInf (F s '' Set.Icc (0 : ℝ) 1) ≤ deriv (fun r => F r xs) s) :
    ∀ x ∈ Set.Ico a b, ∀ r : ℝ,
      Kp * sInf (F x '' Set.Icc (0:ℝ) 1) < r →
      ∃ᶠ z in nhdsWithin x (Set.Ioi x),
        (z - x)⁻¹ * (sInf (F x '' Set.Icc (0:ℝ) 1)
          - sInf (F z '' Set.Icc (0:ℝ) 1)) < r := by sorry

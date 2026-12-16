-- Prove2me | Theorems.hex_9d.hex_68.Thm_Chemotaxis_Paper3_compactMax_dini_of_argmax_upperBound
-- name    : Chemotaxis.Paper3.compactMax_dini_of_argmax_upperBound
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:45:34.015346+00:00
-- url     : https://prove2.me/theorems/9d68dba4-4df2-517c-a958-2e2c46b17a43
-- title:
--   Conditional right-hand Dini estimate for a compact spatial maximum
-- statement:
--   Let $K$ be a nonempty compact pseudometric space, let $a,b\in\mathbb R$, and let $F$ be a real-valued function of time $t\in\mathbb R$ and position $q\in K$. Let $g$ be a real-valued function of time. Define the spatial maximum on $[a,b]$ by $M(t)=\sup_{q\in K}F(t,q)$. This conditional estimate assumes joint continuity of $F$ on $[a,b]\times K$, continuity of each time slice $t\mapsto F(t,q)$ on $[a,b]$, and differentiability of every such slice on $(a,b)$. It also assumes continuity of $M$ on $[a,b]$ and joint continuity of the ordinary time derivative $\partial_t F$ on $[a,b]\times K$, with the derivative taken as zero where it does not exist. For every $s\in[a,b]$ and every $q\in K$ attaining $M(s)$, assume $\partial_t F(s,q)\le g(s)$.
--
--   For every $x\in[a,b)$ and every real $r>g(x)$, points $z$ strictly to the right of $x$ at which the forward difference quotient is less than $r$ occur arbitrarily close to $x$. Precisely,
--
--   $$
--   \forall x\in[a,b)\quad\forall r>g(x)\quad\forall\varepsilon>0\quad
--   \exists z\in(x,x+\varepsilon)\quad
--   \frac{M(z)-M(x)}{z-x}<r.
--   $$
--
--   The result transfers a time derivative bound at maximizing positions to a bound on forward difference quotients along arbitrarily small positive increments. It does not require the quotient inequality to hold for every sufficiently small positive increment.
-- source:
--   Chemotaxis/Paper3/CompactExtremumDini.lean, lines 23-163, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Sequences

set_option maxSynthPendingDepth 3

open Set Filter Topology

theorem Chemotaxis.Paper3.compactMax_dini_of_argmax_upperBound
    {K : Type*} [PseudoMetricSpace K] [CompactSpace K] [Nonempty K]
    {F : ℝ → K → ℝ} {g : ℝ → ℝ} {a b : ℝ}
    (hF : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ (Set.univ : Set K)))
    (hslice_cont : ∀ q : K, ContinuousOn (fun r => F r q) (Icc a b))
    (hslice_diff : ∀ q : K, ∀ s ∈ Ioo a b,
      HasDerivAt (fun r => F r q) (deriv (fun r => F r q) s) s)
    (hM_cont : ContinuousOn
      (fun t => sSup (F t '' (Set.univ : Set K))) (Icc a b))
    (hdF_cont : ContinuousOn
      (Function.uncurry (fun s q => deriv (fun r => F r q) s))
      (Icc a b ×ˢ (Set.univ : Set K)))
    (hbound : ∀ s ∈ Icc a b, ∀ q : K,
      F s q = sSup (F s '' (Set.univ : Set K)) →
      deriv (fun r => F r q) s ≤ g s) :
    ∀ x ∈ Ico a b, ∀ r : ℝ, g x < r →
      ∃ᶠ z in nhdsWithin x (Ioi x),
        (z - x)⁻¹ *
          (sSup (F z '' (Set.univ : Set K)) -
            sSup (F x '' (Set.univ : Set K))) < r := by sorry

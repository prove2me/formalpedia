-- Prove2me | Theorems.hex_b8.hex_92.Thm_MounirSy_DigitCutInformation
-- name    : MounirSy.DigitCutInformation
-- status  : Proved
-- author  : @NeedMoCompute
-- created : 2026-12-19T15:58:18.266567+00:00
-- url     : https://prove2.me/theorems/b892737c-bb2d-55de-a998-0fb4108d5df0
-- title:
--   Mutual information across digit cuts in sets with bounded sum representations
-- statement:
--   Suppose a nonempty set $A$ of $k$ integers in $[0,N)$ has fewer than $2^s$ unordered pairs at each sum, including diagonal pairs. Choose $M_0=1$ and $s$ positive moduli with $q^{2^{s-i+1}}\sqrt{M_{i-1}}\le\sqrt{M_i}$ for $1\le i\le s$ and $q\sqrt{M_s}\le\sqrt N$, where $q\ge1$. For the $i$th cut, take the mutual information in nats between the quotient and remainder of a uniformly sampled element after any shift, modulo $M_i$. The sum of the $s$ mutual informations is at least $\log q-\log((s+1)\sqrt N/k)-s\log(2^{s+3}\sqrt N/k)$.
--
--   This is a structural result toward [Green’s Problem 34](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=18).
-- source:
--   https://github.com/MounirSY4/mathematical-research/blob/v1.8.0/results/018-digit-cuts/DigitCuts.lean#L875

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

theorem MounirSy.DigitCutInformation :
    ∀ (s n : ℕ) (A : Finset ℕ) (M T : ℕ → ℕ) (q : ℝ),
    (∀ r : ℕ, (((A.product A).filter (fun z => z.1 + z.2 = r)).filter
      (fun z => z.1 ≤ z.2)).card < 2^s) →
    (∀ a ∈ A, a < n) → 0 < n → A.Nonempty →
    (M 0 = 1 ∧ ∀ i < s, 0 < M (i+1) ∧
      q^(2^(s-i) : ℕ) * Real.sqrt (M i : ℝ) ≤ Real.sqrt (M (i+1) : ℝ)) →
    1 ≤ q → q * Real.sqrt (M s : ℝ) ≤ Real.sqrt (n : ℝ) →
    Real.log q - Real.log (((s:ℝ)+1) * Real.sqrt (n:ℝ) / A.card) -
      (s:ℝ) * Real.log (4 * 2^(s+1) * Real.sqrt (n:ℝ) / A.card) ≤
      ∑ i ∈ Finset.range s, (∑ a ∈ A,
        Real.log ((A.card:ℝ) / (
          ((A.filter (fun b => (b + T i) / M (i+1) = (a + T i) / M (i+1))).card:ℝ) *
          ((A.filter (fun b => (b + T i) % M (i+1) = (a + T i) % M (i+1))).card:ℝ)))) /
          (A.card:ℝ) := by sorry

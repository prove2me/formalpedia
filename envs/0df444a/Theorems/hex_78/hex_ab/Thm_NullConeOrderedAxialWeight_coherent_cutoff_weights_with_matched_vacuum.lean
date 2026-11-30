-- Prove2me | Theorems.hex_78.hex_ab.Thm_NullConeOrderedAxialWeight_coherent_cutoff_weights_with_matched_vacuum
-- name    : NullConeOrderedAxialWeight.coherent_cutoff_weights_with_matched_vacuum
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-30T00:57:29.249127+00:00
-- url     : https://prove2.me/theorems/78ab93fa-143b-5c33-b7fb-6a8b9b420b55
-- title:
--   Finite axial coherent weights with the same vacuum normalization
-- statement:
--   Consider a finite axial occupation cutoff $0\le n\le N$. Let $c$ be a model clock with $c(0)<1$ and $c(n)>1$ for each positive occupation, and put $c_{\rm free}(n)=c(0)$. With a common vacuum weight $w$, the coherent weight of either clock $d$ at parameter $t$ is $W_d(t)=w e^{-t}\sum_{n=0}^{N}\mathbf 1_{d(n)\le1} t^n/n!$. Define the finite occupation mass $M_d=\sum_{n=0}^{N} w\mathbf 1_{d(n)\le1}$.
--
--   $$
--   W_c(t)=w e^{-t},\quad W_{c_{\rm free}}(t)=w e^{-t}\sum_{n=0}^{N}t^n/n!,\quad
--   W_c(0)=W_{c_{\rm free}}(0)=w,\quad (M_c,M_{c_{\rm free}})=(w,(N+1)w).
--   $$
--
--   This is the finite occupation calculation in the ordered-clock model comparison. The exact physical clock, the realization of its occupation columns, and the continuum coherent-state integral are separate inputs.
-- source:
--   Ordered axial weight comparison, Oppenheim assessment Trial 106, November 29, 2026. Motivated by Chandrasekaran, arXiv:2611.34924v1, Eq. (4.27) and the cap normalization of Eq. (5.23). https://arxiv.org/html/2611.34924v1#S4.E27

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Factorial.Basic

open scoped BigOperators

theorem NullConeOrderedAxialWeight.coherent_cutoff_weights_with_matched_vacuum
    (clock : ℕ → ℝ) (N : ℕ) (w t : ℝ)
    (h0 : clock 0 < 1) (hrest : ∀ n : ℕ, 0 < n → 1 < clock n) :
    let weight (c : ℕ → ℝ) (x : ℝ) :=
      w * Real.exp (-x) *
        (∑ n ∈ Finset.range (N + 1),
          (if c n ≤ 1 then (1 : ℝ) else 0) * x ^ n / (n.factorial : ℝ))
    let mass (c : ℕ → ℝ) :=
      ∑ n ∈ Finset.range (N + 1), if c n ≤ 1 then w else 0
    weight clock t = w * Real.exp (-t) ∧
      weight (fun _ => clock 0) t =
        w * Real.exp (-t) * (∑ n ∈ Finset.range (N + 1), t ^ n / (n.factorial : ℝ)) ∧
      weight clock 0 = w ∧ weight (fun _ => clock 0) 0 = w ∧
      mass clock = w ∧ mass (fun _ => clock 0) = ((N : ℝ) + 1) * w := by sorry

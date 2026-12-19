-- Prove2me | Theorems.hex_ae.hex_e4.Thm_ChoresWMMS_e_lb_batch_packing
-- name    : ChoresWMMS.e_lb_batch_packing
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:37:47.096706+00:00
-- url     : https://prove2.me/theorems/aee459a0-b26b-5afa-901a-6d0a958bab05
-- title:
--   Integral packing of a batch: free capacity $\ge\sum s_k+b\eta$ suffices for items of size $\le\eta$
-- statement:
--   This is a slightly generalized form of Lemma 5.4 (integral packing of one batch) of Nguyen, Elbassioni and Rothe. It is the packing engine behind the WMMS upper bounds in their lower-bound construction, which shows that no universal WMMS approximation factor below $e$ is possible.
--
--   Let $S$ be a finite set of $b=|S|$ bins with capacities $\mathrm{cap}(x)$ and current loads $L(x)\le\mathrm{cap}(x)$, so no bin is overloaded. Let $\eta>0$ and let $m$ new items have sizes $0<s_1,\dots,s_m\le\eta$. If
--   $$
--   \sum_{x\in S}L(x)+\sum_{k=1}^ms_k+b\,\eta\ \le\ \sum_{x\in S}\mathrm{cap}(x),
--   $$
--   then the items can be packed **integrally** into the bins of $S$ without overloading any bin. That is, there is $f:\{1,\dots,m\}\to S$ with
--   $$
--   L(x)+\sum_{k:\,f(k)=x}s_k\le\mathrm{cap}(x)\qquad\text{for every }x\in S.
--   $$
--
--   The term $b\,\eta$ is the reserve that compensates for integrality: total free capacity alone does not suffice, because each bin might have a gap too small for the next whole item. The source states the lemma for equal sizes $s_k=\eta$.
-- source:
--   Nguyen, Elbassioni, Rothe, 'Improving the Bounds on Approximating Weighted Maximin Share for Chores', Section 5.2, Lemma 5.4 (Integral packing of one equal-sized batch), eq. (28), p. 13 (generalized to sizes in (0, eta]).

import Mathlib

namespace ChoresWMMS

open Finset

theorem e_lb_batch_packing {B : Type} [DecidableEq B] (S : Finset B) (cap : B → ℝ) (η : ℝ) :
    ∀ (m : ℕ) (L : B → ℝ) (s : Fin m → ℝ), (∀ x ∈ S, L x ≤ cap x) →
      (∀ k, 0 < s k ∧ s k ≤ η) →
      ∑ x ∈ S, L x + ∑ k, s k + S.card * η ≤ ∑ x ∈ S, cap x →
      ∃ f : Fin m → B, (∀ k, f k ∈ S) ∧
        ∀ x ∈ S, L x + ∑ k, (if f k = x then s k else 0) ≤ cap x := by sorry

end ChoresWMMS

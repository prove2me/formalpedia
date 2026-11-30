-- Prove2me | Theorems.hex_71.hex_ab.Thm_FoundationsML_MultiClass_ovo_ova_training_cost_comparison
-- name    : FoundationsML.MultiClass.ovo_ova_training_cost_comparison
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T07:38:08.780959+00:00
-- url     : https://prove2.me/theorems/71ab66b7-67c5-43bf-9643-2b21e2a7270e
-- title:
--   OVO vs. OVA training cost (Table 9.1)
-- statement:
--   Consider $k\ge2$ classes and a training sample of size $m$ in which every class is represented by $m/k$ points. Suppose that training a binary classifier on $n$ points costs $n^\alpha$ for some exponent $\alpha>0$.
--
--   - **One-versus-all** trains $k$ classifiers on the full sample, at total cost $k\,m^\alpha$.
--   - **One-versus-one** trains $\binom k2=k(k-1)/2$ classifiers, each on the $2m/k$ points of two classes, at total cost
--   $$
--   \frac{k(k-1)}{2}\Bigl(\frac{2m}{k}\Bigr)^{\alpha}.
--   $$
--
--   1. If $\alpha\ge1$ (in particular for $\alpha\in[2,3)$, as for QP-based algorithms such as SVMs), then for every $k\ge2$ and $m\ge0$
--   $$
--   \frac{k(k-1)}{2}\Bigl(\frac{2m}{k}\Bigr)^{\alpha}\le k\,m^{\alpha},
--   $$
--   so training OVO is never more expensive than training OVA.
--   2. If $0<\alpha<1$ (sub-linear training algorithms) and $m>0$, then OVO is strictly more expensive than OVA for all sufficiently large $k$: there is $K$ such that for every $k\ge K$,
--   $$
--   k\,m^{\alpha}<\frac{k(k-1)}{2}\Bigl(\frac{2m}{k}\Bigr)^{\alpha}.
--   $$
--
--   This makes precise the comparison of training times in Table 9.1 and the discussion that follows it. The book writes the OVO cost as $O(k^2(m/k)^\alpha)=O(k^{2-\alpha}m^\alpha)$, and the exact costs above are those expressions with their constants. Under these assumptions the time complexity of training OVO is more favorable than OVA for $\alpha\ge2$, comparable for $\alpha=1$, and only sub-linear algorithms favor OVA.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning (2nd ed., 2018), Section 9.4.2, Table 9.1 and the paragraph following it, p. 230

import Mathlib

open Filter

namespace FoundationsML.MultiClass

theorem ovo_ova_training_cost_comparison :
    (∀ (k : ℕ), 2 ≤ k → ∀ (m α : ℝ), 0 ≤ m → 1 ≤ α →
      ((k : ℝ) * ((k : ℝ) - 1) / 2) * (2 * m / k) ^ α ≤ (k : ℝ) * m ^ α) ∧
    (∀ (m α : ℝ), 0 < m → 0 < α → α < 1 →
      ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
        (k : ℝ) * m ^ α < ((k : ℝ) * ((k : ℝ) - 1) / 2) * (2 * m / k) ^ α) := by sorry

end FoundationsML.MultiClass

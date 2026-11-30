-- Prove2me | Theorems.hex_b4.hex_65.Thm_IDPDilation_lemma_17_truncation_limit
-- name    : IDPDilation.lemma_17_truncation_limit
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:28:07.185072+00:00
-- url     : https://prove2.me/theorems/b4653b84-f461-589b-aaea-0d6c555ca62b
-- title:
--   Lemma 17: truncations $\sum_j\max\{l,f_j\}$ of an objective unbounded below have infimum $\to-\infty$
-- statement:
--   Let $F\subseteq\mathbb Z^n$ be a set of integer points and $f(x)=\sum_jf_j(x_j)$ a separable function such that $\inf_{x\in F}f(x)=-\infty$, i.e. for every $B\in\mathbb R$ some $x\in F$ has $f(x)<B$. For $l\in\mathbb R$ consider the truncated objective
--
--   $$\tilde f_l(x)=\sum_{j}\max\{l,\ f_j(x_j)\}.$$
--
--   Then $\inf_{x\in F}\tilde f_l(x)\to-\infty$ as $l\to-\infty$: for every $B$ there is $l_0$ such that for all $l\le l_0$ some $x\in F$ has $\tilde f_l(x)<B$.
--
--   In the proof of Lemma 17 of Ligthart, $F$ is the set of integer solutions of $Ax=r+M[z_{i^*};0]$. The lemma is the claim that $\tilde h_l(z_{i^*})=\min\{\tilde f_l(x)\mid Ax=r+M[z_{i^*};0],\,x\in\mathbb Z^n\}$ converges to $-\infty$ as $l\to-\infty$. The truncated objective $\tilde f_l$ is bounded below, so the finite case of the argument applies to it.
--
--   **Formalization Note** The values $f_j(x_j)$ are taken real, since points where $f$ is infinite never witness small values.
-- source:
--   K. Ligthart, Integer decomposition property and dilations (cited as [Lig26] in Koutecký–Lassota–Ligthart, 4-Block IP is in FPT), proof of Lemma 17, p. 19: 'If there is a z_{i*} in (10) so that h(z_{i*}) = −∞, we need to argue that h(0) = −∞ ... using a different separable convex objective function f̃_l(x) = Σ_j max{l, f_j(x_j)}. Note that h̃_l(z_{i*}) = min{f̃_l(x) | Ax = r + M[z_{i*};0], x in Z^n} converges to −∞ as l → −∞. Now, convex extensibility applied to h̃_l shows that h(0) ≤ h̃_l(0) ≤ Σ λ_i h̃_l(z_i) ≤ λ_{i*} h̃_l(z_{i*}) + Σ_{i≠i*} λ_i h̃_l(z_i), where the former term converges to −∞ as l → −∞ and the latter term is bounded from above.'

import Mathlib

namespace IDPDilation

theorem lemma_17_truncation_limit {n : ℕ} (F : Set (Fin n → ℤ)) (f : Fin n → ℤ → ℝ)
    (hinf : ∀ B : ℝ, ∃ x ∈ F, ∑ j, f j (x j) < B) :
    ∀ B : ℝ, ∃ l₀ : ℝ, ∀ l ≤ l₀, ∃ x ∈ F, ∑ j, max l (f j (x j)) < B := by
  sorry

end IDPDilation

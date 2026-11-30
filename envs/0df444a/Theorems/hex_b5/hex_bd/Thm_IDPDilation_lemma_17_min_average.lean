-- Prove2me | Theorems.hex_b5.hex_bd.Thm_IDPDilation_lemma_17_min_average
-- name    : IDPDilation.lemma_17_min_average
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:19:39.253699+00:00
-- url     : https://prove2.me/theorems/b5bd5dcc-16a4-5041-bcea-1a91d9a69a66
-- title:
--   Lemma 17 averaging step: $\hat k\,a\le\sum v_i\le\sum w_i+(\hat k-k)a$ gives $a\le\frac1k\sum w_i$
-- statement:
--   Let $1\le k\le\hat k$ be integers, let $a\in\mathbb R$, and let $v_1,\dots,v_{\hat k}$ and $w_1,\dots,w_k$ be real numbers with $a\le v_i$ for all $i$ and
--
--   $$\sum_{i=1}^{\hat k}v_i\le\sum_{i=1}^{k}w_i+(\hat k-k)\,a .$$
--
--   Then
--
--   $$a\le\frac1k\sum_{i=1}^{k}w_i ,$$
--
--   and in particular $a\le w_i$ for some $i$.
--
--   This is the averaging step in the proof of Lemma 17 of Ligthart. There $a=\tilde f(x^*)$ is the minimum of the penalized objective over the solutions of $Ax=r$, the $v_i=\tilde f(\hat x_i)$ come from Claim 17.1 (applied to $x_1,\dots,x_k$ padded with copies of $x^*$), and $w_i=\tilde f(x_i)$. The source writes: '$\hat k\tilde f(x^*)\le\hat k\tilde f(\hat x_1)\le\sum_{i\in[\hat k]}\tilde f(x_i)=\sum_{i\in[k]}\tilde f(x_i)+(\hat k-k)\tilde f(x^*)\Rightarrow k\tilde f(x^*)\le\sum_{i\in[k]}\tilde f(x_i)\Rightarrow\tilde f(x^*)\le\frac1k\sum_{i\in[k]}\tilde f(x_i)$. In particular, $\tilde f(x^*)\le\max_{i\in[k]}\tilde f(x_i)$.'
-- source:
--   K. Ligthart, Integer decomposition property and dilations (cited as [Lig26] in Koutecký–Lassota–Ligthart, 4-Block IP is in FPT), proof of Lemma 17, pp. 18-19: the chain k̂ f̃(x*) ≤ k̂ f̃(x̂1) ≤ Σ_{i∈[k̂]} f̃(x_i) = Σ_{i∈[k]} f̃(x_i) + (k̂ − k) f̃(x*) ⇒ f̃(x*) ≤ (1/k) Σ_{i∈[k]} f̃(x_i); 'In particular, f̃(x*) ≤ max_{i∈[k]} f̃(x_i)'.

import Mathlib

namespace IDPDilation

theorem lemma_17_min_average {k k' : ℕ} (hk : 1 ≤ k) (hkk : k ≤ k') (a : ℝ)
    (v : Fin k' → ℝ) (w : Fin k → ℝ) (hmin : ∀ i, a ≤ v i)
    (hsum : ∑ i, v i ≤ ∑ i, w i + ((k' - k : ℕ) : ℝ) * a) :
    a ≤ (1 / (k : ℝ)) * ∑ i, w i ∧ ∃ i, a ≤ w i := by
  sorry

end IDPDilation

-- Prove2me | Theorems.hex_73.hex_74.Thm_MultiAccessLogspace_Halting_lemma_5_2_choice_of_k
-- name    : MultiAccessLogspace.Halting.lemma_5_2_choice_of_k
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:32:14.810793+00:00
-- url     : https://prove2.me/theorems/73748486-0b1b-4458-bace-8457150c5ed1
-- title:
--   Choice of $k=\mathrm{poly}(n,t)$ with $(T+1)^{2t}<0.01\cdot2^k$
-- statement:
--   This is the choice of the error parameter $k$ at the start of the proof of Lemma 5.2.
--
--   By Lemma 5.1, an error-$2^{-k}$ computation of $f$ on an $n$-bit input runs in time $T=c(k+1)^a\,2^{c(n+1)^a}$, for constants $c,a$. Because $T$ grows slowly with $k$, $k$ can be chosen polynomial in $n$ and $t$ with $(T+1)^{2t}<0.01\cdot 2^{k}$. Precisely: for all $c,a\in\mathbb N$ there are $C,e\in\mathbb N$ such that for all $n,t$, with $k=C(n+t+1)^e$,
--
--   $$
--   100\cdot\bigl(c(k+1)^a\,2^{c(n+1)^a}+1\bigr)^{2t}<2^{k}.
--   $$
--
--   With $\delta=2^{-k}$ this gives the two bad-event bounds of the proof: $\delta\,(T+1)^{2t}<0.01$ for the union bound over simulated computations, and $2\delta\,(T+1)^{2t}<0.02$ via Lemma 3.7.
--
--   **Formalization Note** The time bound is written out as $c(k+1)^a2^{c(n+1)^a}$, i.e. `polyBound c a k * 2 ^ polyBound c a n` in the notation of Lemma 5.1; the constant $100$ encodes $0.01$.
-- source:
--   Hoza, Multi-Access Randomness Saves Space, Even for Halting Algorithms (STOC 2027 submission #92), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/92.pdf, Section 5.2, proof of Lemma 5.2 (PDF p. 10): "Because T grows slowly with k, we can fix a value k = poly(|x|, t) such that (T + 1)^{2t} < 0.01 · 2^k"

import Mathlib

namespace MultiAccessLogspace.Halting

theorem lemma_5_2_choice_of_k (c a : ℕ) : ∃ C e : ℕ, ∀ n t : ℕ,
    100 * (c * (C * (n + t + 1) ^ e + 1) ^ a * 2 ^ (c * (n + 1) ^ a) + 1) ^ (2 * t) <
      2 ^ (C * (n + t + 1) ^ e) := by sorry

end MultiAccessLogspace.Halting

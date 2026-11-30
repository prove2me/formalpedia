-- Prove2me | Theorems.hex_b2.hex_e2.Thm_PolyTimeMBLG_Monotone_Alg_count_bound
-- name    : PolyTimeMBLG.Monotone.Alg.count_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T14:38:07.849143+00:00
-- url     : https://prove2.me/theorems/b2e27914-d321-4242-9bc7-154a65f29e41
-- title:
--   Potential argument: each word is output at most $n+1$ times at crucial moments
-- statement:
--   Let $x^1,\dots,x^N$ be distinct words of $\{0,1\}^n$ and write $S_i=\{x^1,\dots,x^i\}$. Suppose that at each index $i<N$ a flag $c_i\in\{0,1\}$ ("crucial") and a word $o_i$ are given, and let
--
--   $$\mathrm{cnt}_i(y)=\#\{j<i : c_j=1,\ o_j=y\}$$
--
--   be the number of crucial moments before $i$ at which $y$ was output. Assume that at every crucial index $i$:
--
--   1. $S_i$ is upward closed in the inclusion order;
--   2. $o_i\notin S_i$;
--   3. $\mathrm{cnt}_i(o_i)\le \mathrm{cnt}_i(w)$ for every maximal element $w$ of the complement of $S_i$.
--
--   Then every word $y$ satisfies $\mathrm{cnt}_N(y)\le n+1$.
--
--   This is the mistake-counting core of Theorem 11, proved by the coin potential of Lemma 12: the quantity $\sum_{y\notin S_i}(2^{\mathrm{cnt}_i(y)}-1)$ grows by at most one per crucial moment, while $N\le 2^n$.
-- source:
--   Jimenez, Kozachinskiy, Opazo, Polynomial-Time Mistake-Bounded Language Generation, STOC 2027 submission #402, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/402.pdf, Section 5, proof of Theorem 11, pp. 7-8 (game with numbers and Lemma 12, p. 8)

import Mathlib

namespace PolyTimeMBLG.Monotone.Alg

theorem count_bound {n : ℕ} (xs : List (Fin n → Bool)) (hxs : xs.Nodup)
    (c : ℕ → Bool) (o : ℕ → Fin n → Bool)
    (hcr : ∀ i < xs.length, c i = true →
      (∀ x ∈ xs.take i, ∀ y, x ≤ y → y ∈ xs.take i) ∧ o i ∉ xs.take i ∧
      ∀ w, w ∉ xs.take i → (∀ z, w < z → z ∈ xs.take i) →
        ((Finset.range i).filter (fun j => c j = true ∧ o j = o i)).card ≤
          ((Finset.range i).filter (fun j => c j = true ∧ o j = w)).card)
    (y : Fin n → Bool) :
    ((Finset.range xs.length).filter (fun j => c j = true ∧ o j = y)).card ≤ n + 1 := by sorry

end PolyTimeMBLG.Monotone.Alg

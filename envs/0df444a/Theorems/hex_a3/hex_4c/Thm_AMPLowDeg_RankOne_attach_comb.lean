-- Prove2me | Theorems.hex_a3.hex_4c.Thm_AMPLowDeg_RankOne_attach_comb
-- name    : AMPLowDeg.RankOne.attach_comb
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T23:28:31.039726+00:00
-- url     : https://prove2.me/theorems/a34cb94f-c476-50d6-97ed-10aabb003b59
-- title:
--   Weighted count of forests attached to a base set
-- statement:
--   Let $s\ge0$ and $a_k\ge0$ with $\sum_{k=0}^m a_ks^k/k!\le s$ for every $m$. Let $V_0\subseteq[n]$ and $c\ge0$ be a weight on multi-indices $k\in\mathbb N_0^{n}$. Then for every $D$,
--
--   $$\sum_{\substack{F\text{ attached to }V_0\\|F|\le D}}\frac{c(k(F))}{n^{|F|}}\prod_{j\in V(F)\setminus V_0}a_{\deg_F(j)-1}\ \le\ \sum_{k\in\{0..D\}^{V_0}}\frac{c(k)\,s^{|k|}}{k!},$$
--
--   where $k(F)_i=\deg_F(i)$ for $i\in V_0$ (and $0$ elsewhere). The trees hanging at a base vertex are ordered ($k!$ orderings), their vertex constraints dropped, and each branch weighs at most $s$ by the recursion of the proof of Lemma 2.4.
-- source:
--   Zhangsong Li, Almost Sharp Equivalence between AMP and Low-Degree Polynomials, STOC 2027 submission #180, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/180.pdf, proofs of Lemma 2.4 (pp. 13-14) and Lemma 6.1, eqs. (6.3)-(6.4) (pp. 14-16)

import Mathlib
import Definitions.hex_40.hex_4c.Def_AMPLowDeg_RankOne_Lib

open MeasureTheory ProbabilityTheory
open Classical

namespace AMPLowDeg.RankOne

theorem attach_comb (n D : ℕ) (hn : 0 < n) (s : ℝ) (hs : 0 ≤ s) (a : ℕ → ℝ) (ha0 : ∀ k, 0 ≤ a k)
    (ha : ∀ m : ℕ, ∑ k ∈ Finset.range (m + 1), a k * s ^ k / (k.factorial : ℝ) ≤ s)
    (V0 : Finset (Fin n)) (c : (Fin n → ℕ) → ℝ) (hc : ∀ k, 0 ≤ c k) :
    ∑ F ∈ (multiIdx n D).filter (fun F => Attached V0 F),
        c (fun i => if i ∈ V0 then deg F i else 0) *
          (∏ j ∈ vertexSet F \ V0, a (deg F j - 1)) / (n : ℝ) ^ absIdx F ≤
      ∑ k ∈ Fintype.piFinset (fun i : Fin n => if i ∈ V0 then Finset.range (D + 1) else {0}),
        c k * s ^ (∑ i, k i) / (∏ i, ((k i).factorial : ℝ)) := by sorry

end AMPLowDeg.RankOne

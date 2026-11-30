-- Prove2me | Theorems.hex_9f.hex_37.Thm_ExactDynamicSSSP_ExpectedUpdate_simple_paths_first_moment
-- name    : ExactDynamicSSSP.ExpectedUpdate.simple_paths_first_moment
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:30:47.08414+00:00
-- url     : https://prove2.me/theorems/9f37e9d3-aafc-5f6e-b8f2-30b5b7b11bfb
-- title:
--   First moment of simple paths from $s$ in $\mathcal G_{n,j}$
-- statement:
--   Let $G$ be drawn from $\mathcal G_{n,j}$, the uniform law on $j$-element sets of ordered pairs $(u,v)$ with $u\ne v$ (weights play no role here), and fix a vertex $s$. For $k\ge0$ let $P_k$ be the number of simple $k$-arc paths starting at $s$, i.e. of sequences of distinct vertices $s=x_0,x_1,\dots,x_k$ with every arc $x_{i}\to x_{i+1}$ present.
--
--   **Claim.** For all $n$, $s$, $0\le j\le N=n(n-1)$ and $k\ge0$,
--
--   $$\mathbb E_j\,P_k\le\Big(\frac jn\Big)^k.$$
--
--   There are $(n-1)(n-2)\cdots(n-k)$ candidate sequences and $k$ given distinct arcs are all present with probability $(j)_k/(N)_k\le (j/N)^k$; since $(n-1)/N=1/n$ the bound follows. This first-moment estimate controls the expected size of BFS balls and the total hop count in the subcritical regime.
-- source:
--   Liang–Chen–Zhang, STOC 2027 submission #223, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/223.pdf, proof of Lemma 6.5 (p. 10) and eq. (19) in the proof of Theorem 6.3 (p. 11)

import Mathlib
import Definitions.hex_8b.hex_1e.Def_ExactDynamicSSSP_ExpectedUpdate_RandomModel

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace ExactDynamicSSSP.ExpectedUpdate

/-- First moment of simple paths in `𝒢_{n,j}`: the expected number of simple `k`-arc paths
starting at `s` (injective vertex sequences `f 0 = s, …, f k` with consecutive arcs present) is at
most `(j/n)^k`. -/
theorem simple_paths_first_moment {n : ℕ} (C : ℝ) (hC : 0 < C) (s : Fin n) (j k : ℕ)
    (hj : j ≤ numPairs n) :
    ∫⁻ g, ((Finset.univ.filter (fun f : Fin (k + 1) → Fin n => Function.Injective f ∧ f 0 = s ∧
        ∀ i : Fin k, g.graph.Adj (f i.castSucc) (f i.succ))).card : ℝ≥0∞) ∂(gnm n C j) ≤
      ENNReal.ofReal (((j : ℝ) / n) ^ k) := by sorry

end ExactDynamicSSSP.ExpectedUpdate

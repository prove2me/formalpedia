-- Prove2me | Theorems.hex_7c.hex_3a.Thm_DirectedGlobalMincut_Sampling_one_respect_two_sided
-- name    : DirectedGlobalMincut.Sampling.one_respect_two_sided
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T17:50:21.006101+00:00
-- url     : https://prove2.me/theorems/7c3af3db-3bf1-4140-ae23-913aaeef760b
-- title:
--   $2-\mathbb E[X]\le\Pr[X=1]$ and $(|S|-1)\Pr[X=1]\le|S|-\mathbb E[X]$
-- statement:
--   Two-sided bounds on the probability that a random arborescence $1$-respects a cut.
--
--   Let $(c_i,U_i)_{i\le k}$ be a probability distribution on spanning $r$-arborescences of $G$ ($c_i\ge0$, $\sum_ic_i=1$), and let $S$ be a rooted cut (nonempty, $r\notin S$). Write $X=|U\cap\delta^{\mathrm{in}}(S)|$ for the number of tree arcs entering $S$ and $p=\Pr[X=1]$. Then
--
--   $$2-\mathbb E[X]\ \le\ p\qquad\text{and}\qquad(|S|-1)\,p\ \le\ |S|-\mathbb E[X],$$
--
--   where $\mathbb E[X]=\sum_{e\in\delta^{\mathrm{in}}(S)}\sum_ic_i\mathbf 1_{U_i}(e)$.
--
--   The lower bound is the integer Markov step in the proof of Theorem 1.1 and uses $X\ge1$. The upper bound uses $X\le|S|$, which holds because an arborescence has at most one arc into each vertex. For $|S|=2$ the two bounds coincide, giving $p=2-\mathbb E[X]$. In general, a large expected crossing number forces a small $1$-respecting probability on small cuts.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 2, proof of Theorem 1.1, p. 3: 'Since X >= 1 is an integer, E[X] >= 2 - Pr[X = 1]'; two-sided version using 1 <= X <= |S| (in-degree one in an arborescence); https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem one_respect_two_sided {n m : ℕ} (G : Graph n m) (r : Fin n) (k : ℕ) (c : Fin k → ℝ)
    (U : Fin k → Finset (Fin m)) (hc0 : ∀ i, 0 ≤ c i) (hc1 : ∑ i, c i = 1)
    (hU : ∀ i, IsTree G r (U i)) (S : Finset (Fin n)) (hS : IsRootedCut r S) :
    2 - ∑ e ∈ G.enteringArcs S, ∑ i, c i * incidence (U i) e ≤
      ∑ i, c i * (if OneRespects G (U i) S then 1 else 0) ∧
    ((S.card : ℝ) - 1) * ∑ i, c i * (if OneRespects G (U i) S then 1 else 0) ≤
      S.card - ∑ e ∈ G.enteringArcs S, ∑ i, c i * incidence (U i) e := by sorry

end DirectedGlobalMincut.Sampling

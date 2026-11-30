-- Prove2me | Theorems.hex_49.hex_4e.Thm_MildHamilton_Main_good_layout_exists
-- name    : MildHamilton.Main.good_layout_exists
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:07:39.881615+00:00
-- url     : https://prove2.me/theorems/494ea2a9-6818-55b3-9805-ebbc0298e060
-- title:
--   Part 1 of Theorem 1.3: a random partition gives a good layout
-- statement:
--   Let $G$ be an $(n,d,\lambda)$-graph with $\lambda\le(1-\delta)d$ and $0<\delta\le\frac12$, $n\ge16$. Let $s,m_R,m_Q,m,h,T$ be non-negative integers with $T\ge1$, $m,m_R,m_Q\ge2$,
--   $$s+2m_R+2m_Q+2m+2h+Tm\le n,\qquad \frac{m}{n},\frac{m_R}{n},\frac{m_Q}{n}\le\frac\delta{100},\qquad h\le\frac{\delta m}{2000},$$
--   and, writing $L=\log n$,
--   $$\frac{md}{n},\ \frac{m_Rd}{n},\ \frac{m_Qd}{n}\ \ge\ 10^{10}\delta^{-2}L,\qquad \frac{sd}{n}\ge10^4L .$$
--   Then $V(G)$ has a good layout with block sizes $s,m_R,m_Q,m,h$ and $T$ layers (see the definition `Def_MildHamilton_Main_Assembly`): all the listed pairs of blocks are good pairs (cut-dense and nearly regular), the reservoir block $R_C$ has nearly regular degrees, the small blocks $A_1,B_1$ receive few edges from every vertex, and every vertex has nearly the expected number of neighbours in each prefix $A_0\cup B_0\cup C_1\cup\dots\cup C_t$.
--
--   This is Part 1 of the proof of Theorem 1.3 (p. 12): a uniformly random partition has all these properties simultaneously with positive probability, by Lemma 2.2, Lemma 2.1 and hypergeometric concentration with a union bound.
-- source:
--   Muyesser, Hamiltonicity of mildly pseudorandom regular graphs, STOC 2027 submission #233, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/233.pdf, Part 1 of the proof of Theorem 1.3, p. 12

import Mathlib
import Definitions.hex_69.hex_7e.Def_MildHamilton_Main_Spectral
import Definitions.hex_8b.hex_99.Def_MildHamilton_Main_Assembly
import Definitions.hex_03.hex_19.Def_ExplicitExpanders_Attach_IsNDLambda

namespace MildHamilton.Main

/-- Part 1 of the proof of Theorem 1.3: a uniformly random partition of `V(G)` into blocks of the
prescribed sizes is good with positive probability; in particular a good layout exists. -/
theorem good_layout_exists {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (n d : ℕ) (lam δ : ℝ) (hG : ExplicitExpanders.Attach.IsNDLambda G n d lam)
    (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) (hlam : lam ≤ (1 - δ) * d) (s mR mQ m h T : ℕ)
    (hsize : s + 2 * mR + 2 * mQ + 2 * m + 2 * h + T * m ≤ n) (hT : 1 ≤ T) (hn : 16 ≤ n)
    (hm : 2 ≤ m) (hmR : 2 ≤ mR) (hmQ : 2 ≤ mQ)
    (hfm : (m : ℝ) / n ≤ δ / 100) (hfR : (mR : ℝ) / n ≤ δ / 100) (hfQ : (mQ : ℝ) / n ≤ δ / 100)
    (hD : 10 ^ 10 * δ ^ (-2 : ℤ) * Real.log n ≤ (m : ℝ) / n * d)
    (hDU : 10 ^ 10 * δ ^ (-2 : ℤ) * Real.log n ≤ (mR : ℝ) / n * d)
    (hDQ : 10 ^ 10 * δ ^ (-2 : ℤ) * Real.log n ≤ (mQ : ℝ) / n * d)
    (hDC : 10 ^ 4 * Real.log n ≤ (s : ℝ) / n * d)
    (hh : (h : ℝ) ≤ δ * m / 2000) :
    ∃ L : Layout V, L.IsGood G d δ s mR mQ m h T := by sorry

end MildHamilton.Main

-- Prove2me | Theorems.hex_6c.hex_8a.Thm_LL_Decomp349PrimeRiemann2_prc_closed_riemann
-- name    : LL_Decomp349PrimeRiemann2.prc_closed_riemann
-- status  : Proved
-- author  : @sthubbar
-- created : 2026-12-01T21:29:04.109157+00:00
-- url     : https://prove2.me/theorems/6c8a6c34-7802-5a68-8846-7c8d4b7d08c1
-- title:
--   Riemann sum limit over prime pairs in a closed region
-- statement:
--   Let $0<a\le b\le1$, let $lo,hi$ be continuous on $[a,b]$ with $0<lo(t)\le hi(t)\le1$ there, and let $g:\mathbb R^2\to\mathbb R$ be continuous on $\{(t,u):t\in[a,b],\ u\in[lo(t),hi(t)]\}$. Suppose that for all $0<a'\le b'\le1$, $\sum_{p\le N,\ \log p/\log N\in[a',b']}1/p\to\log b'-\log a'$. Then as $N\to\infty$, $\sum_{(p,q)}g(\log p/\log N,\log q/\log N)/(pq)$ over prime pairs $p,q\le N$ with $\log p/\log N\in[a,b]$ and $\log q/\log N\in[lo(t),hi(t)]$, $t=\log p/\log N$, tends to $\int_a^b\int_{lo(t)}^{hi(t)}g(t,u)/(tu)\,du\,dt$.
-- source:
--   J. Wu, Chen's double sieve, Goldbach's conjecture and the twin prime problem, Acta Arith. 114 (2004), 215-273, arXiv:0705.1652, https://arxiv.org/abs/0705.1652, page 39, display 10.5, and page 41, displays 10.9 to 10.11

import Mathlib
import Definitions.hex_2d.hex_7e.Def_LL_Decomp349PrimeRiemann2_prcMertens
import Definitions.hex_13.hex_36.Def_LL_Decomp349PrimeRiemann2_prcClosed

open Real Finset Filter Set
open scoped Classical Topology

namespace LL_Decomp349PrimeRiemann2
theorem prc_closed_riemann {a b : ℝ} {lo hi : ℝ → ℝ} {g : ℝ × ℝ → ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb1 : b ≤ 1)
    (hlo : ContinuousOn lo (Icc a b)) (hhi : ContinuousOn hi (Icc a b))
    (hlo0 : ∀ t ∈ Icc a b, 0 < lo t) (hlohi : ∀ t ∈ Icc a b, lo t ≤ hi t)
    (hhi1 : ∀ t ∈ Icc a b, hi t ≤ 1)
    (hg : ContinuousOn g {x : ℝ × ℝ | x.1 ∈ Icc a b ∧ x.2 ∈ Icc (lo x.1) (hi x.1)})
    (hM : ∀ a' b' : ℝ, 0 < a' → a' ≤ b' → b' ≤ 1 →
      Tendsto (fun N : ℕ => prcMertens a' b' N) atTop (𝓝 (log b' - log a'))) :
    Tendsto (fun N : ℕ => ∑ q ∈ prcClosed a b lo hi N,
      g (log (q.1 : ℝ) / log N, log (q.2 : ℝ) / log N) / ((q.1 : ℝ) * q.2)) atTop
      (𝓝 (∫ t in a..b, ∫ u in lo t..hi t, g (t, u) / (t * u))) := by sorry
end LL_Decomp349PrimeRiemann2

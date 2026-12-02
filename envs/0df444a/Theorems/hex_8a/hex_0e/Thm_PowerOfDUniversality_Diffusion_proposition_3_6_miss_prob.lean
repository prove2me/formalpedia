-- Prove2me | Theorems.hex_8a.hex_0e.Thm_PowerOfDUniversality_Diffusion_proposition_3_6_miss_prob
-- name    : PowerOfDUniversality.Diffusion.proposition_3_6_miss_prob
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T08:31:12.632161+00:00
-- url     : https://prove2.me/theorems/8a0e3b21-a56c-5599-9348-f5b7d440f779
-- title:
--   Proposition 3.6, per-arrival bound: $\mathbb P(\text{JSQ}(d)\text{ choice}>n+1)\le\frac{\lambda}{\lambda+N}(1-n/N)^d$
-- statement:
--   Consider the uniformized construction of the JSQ$(d)$ system with $N$ servers, arrival rate $\lambda\ge0$ and $1\le d\le N$ sampled servers. Each clock event carries an independent mark. With probability $\lambda/(\lambda+N)$ the mark is an arrival together with a uniformly random $d$-subset $S$ of the ordered positions $\{1,\dots,N\}$ (sampling without replacement), and the JSQ$(d)$ scheme sends the task to position $\min S$. Otherwise the mark is a departure.
--
--   For every $0\le n\le N$,
--
--   $$\mathbb P\bigl(\text{the event is an arrival and }\min S>n+1\bigr)\;\le\;\frac{\lambda}{\lambda+N}\Bigl(1-\frac nN\Bigr)^{d}.$$
--
--   The event on the left is the event that the JSQ$(d)$ choice misses the $n+1$ lowest ordered servers. These are precisely the arrivals at which JSQ$(d)$ and the scheme JSQ$(n,d)$ differ in decision. This is the estimate $p\le(1-n/N)^d$ at the heart of the proof of Proposition 3.6, and with Proposition 3.5 it controls the distance between the two S-coupled systems.
--
--   **Formalization Note** The JSQ$(d)$ choice is the infimum of the sampled set of positions; the mark law is a finite sum of point masses on the arrival marks (one for each $d$-subset) and on the departure marks.
-- source:
--   Mukherjee, Borst, van Leeuwaarden & Whiting, Universality of Power-of-d Load Balancing in Many-Server Systems, arXiv:1612.00723v2, p. 15, proof of Proposition 3.6 (the probability p = (1 - n/N)^d that JSQ(d) selects none of the n lowest ordered servers)

import Mathlib
import Definitions.hex_22.hex_45.Def_PowerOfDUniversality_Diffusion_System

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace PowerOfDUniversality.Diffusion

/-- **The per-arrival estimate in the proof of Proposition 3.6** (Mukherjee, Borst,
van Leeuwaarden & Whiting, arXiv:1612.00723v2, p. 15). Under the mark law of the uniformized
JSQ(d) system with `N` servers, `1 ≤ d ≤ N` samples and arrival rate `λ ≥ 0`, the probability
that an event is an arrival whose JSQ(d) choice (the lowest sampled ordered position) lies
outside the `n + 1` lowest ordered positions is at most `λ/(λ + N) · (1 − n/N)^d`, for every
`n ≤ N`. These are exactly the arrivals at which JSQ(d) and JSQ(n, d) differ in decision. -/
theorem proposition_3_6_miss_prob (N d n : ℕ) (lam : ℝ) (hlam : 0 ≤ lam) (hd1 : 1 ≤ d)
    (hdN : d ≤ N) (hn : n ≤ N) :
    markLaw N d lam {m | m.arrival = true ∧ n + 1 < jsqdPosition m} ≤
      ENNReal.ofReal (lam / (lam + N) * (1 - (n : ℝ) / N) ^ d) := by sorry

end PowerOfDUniversality.Diffusion

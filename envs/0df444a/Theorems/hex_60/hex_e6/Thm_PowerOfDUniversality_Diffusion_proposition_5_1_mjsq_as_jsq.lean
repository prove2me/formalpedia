-- Prove2me | Theorems.hex_60.hex_e6.Thm_PowerOfDUniversality_Diffusion_proposition_5_1_mjsq_as_jsq
-- name    : PowerOfDUniversality.Diffusion.proposition_5_1_mjsq_as_jsq
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T15:50:50.09804+00:00
-- url     : https://prove2.me/theorems/60e6291a-1fff-58e8-8b52-0c1ed294e99d
-- title:
--   MJSQ$(n)$ with $N$ servers is JSQ with $N-n$ servers (thinned, pathwise)
-- statement:
--   Consider the uniformized event recursion of a system with $N$ servers and buffer $b$, in the occupancy representation: $Q_i$ is the number of servers with at least $i$ tasks. Each event $r=1,2,\dots$ carries a mark $M_r$. An arrival mark sends the task to an ordered server chosen by the dispatch rule. A departure mark at ordered position $k\in\{1,\dots,N\}$ removes a task from the $k$-th ordered server, if that server is busy. Ordered positions count from the shortest queue.
--
--   Under **MJSQ$(n)$**, $0\le n<N$, every arrival joins the $(n+1)$-th ordered server. Under **JSQ** on $\bar N=N-n$ servers every arrival joins the first ordered server.
--
--   Start MJSQ$(n)$ from an occupancy state $Q(0)$ with at least $n$ idle servers, $Q_1(0)\le N-n$.
--
--   **Thinning.** Call event $r$ *kept* if it is an arrival or a departure at a position $k>n$, and let
--   $$\kappa(m)=\#\{r\le m:\ \text{event } r \text{ is kept}\}.$$
--   Let $M'$ be marks for an $\bar N$-server system such that the $\kappa(r)$-th mark $M'_{\kappa(r)}$ of every kept event $r$ has the same type as $M_r$ and, for a departure, position $k-n$.
--
--   Then for every $m\ge0$:
--
--   1. $Q^{\mathrm{MJSQ}(n)}_i(m)=Q^{\mathrm{JSQ},\bar N}_i(\kappa(m))$ for all levels $i\ge1$. Here the JSQ system on $\bar N$ servers starts from the same state, with $Q_0=\bar N$, and is driven by $M'$.
--   2. $Q^{\mathrm{MJSQ}(n)}_1(m)\le N-n$: at least $n$ servers remain idle.
--
--   This makes precise the paper's remark that MJSQ$(n)$ "is effectively the JSQ policy when the system always maintains $n$ idle servers, or equivalently, uses only $N-n$ servers". It is the identification behind Claim (i) in the proof of Proposition 5.1: the dropped events are the potential departures of the $n$ idle servers, so in law they are a thinning of the uniformized clock.
--
--   **Formalization Note** States are functions $\mathbb N\to\mathbb N$ with $Q_0$ equal to the number of servers, so the comparison resets level $0$ from $N$ to $N-n$. The marks $M'$ are constrained only at the indices $\kappa(r)$ of kept events, and the arrival samples are irrelevant for both rules.
-- source:
--   Mukherjee, Borst, van Leeuwaarden & Whiting, Universality of Power-of-d Load Balancing in Many-Server Systems, arXiv:1612.00723v2, p. 12 (definition of MJSQ(n(N)) before Proposition 3.2) and p. 32 (proof of Proposition 5.1, Claim (i))

import Mathlib
import Definitions.hex_3d.hex_50.Def_PowerOfDUniversality_Diffusion_Schemes

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace PowerOfDUniversality.Diffusion

/-- **MJSQ(n) with `N` servers is JSQ with `N − n` servers** (Mukherjee, Borst, van Leeuwaarden &
Whiting, arXiv:1612.00723v2, p. 12: MJSQ(n) "is effectively the JSQ policy when the system always
maintains `n` idle servers, or equivalently, uses only `N − n` servers"; p. 32, proof of
Proposition 5.1, Claim (i)). Pathwise form in the uniformized construction: start MJSQ(n) on `N`
servers from an occupancy state with at least `n` idle servers (`Q₁ ≤ N − n`). Drop the departure
events at ordered positions `1, …, n` (they hit idle servers) and lower the positions of the other
departures by `n`; the kept events, renumbered, drive JSQ on `N − n` servers from the same state
(with `Q₀ = N − n`). Then after any number `m` of events the two occupancy states agree at every
level `i ≥ 1`, and at least `n` servers of the MJSQ(n) system stay idle. -/
theorem proposition_5_1_mjsq_as_jsq (b : ℕ∞) (N n : ℕ) (hn : n < N) (Q₀ : ℕ → ℕ)
    (hQ₀ : IsOccupancy N b Q₀) (h1 : Q₀ 1 ≤ N - n) (M M' : ℕ → Mark)
    (hM : ∀ r, 1 ≤ r → (M r).arrival = false → 1 ≤ (M r).pos ∧ (M r).pos ≤ N)
    (hM' : ∀ r, 1 ≤ r → ((M r).arrival = true ∨ n < (M r).pos) →
      (M' ((Finset.Icc 1 r).filter (fun s => (M s).arrival = true ∨ n < (M s).pos)).card).arrival =
        (M r).arrival ∧
      ((M r).arrival = false →
        (M' ((Finset.Icc 1 r).filter
          (fun s => (M s).arrival = true ∨ n < (M s).pos)).card).pos + n = (M r).pos))
    (m : ℕ) :
    Function.update (stateAfterRule b N (mjsqPosition n) Q₀ M m) 0 (N - n) =
      stateAfterRule b (N - n) jsqPosition (Function.update Q₀ 0 (N - n)) M'
        ((Finset.Icc 1 m).filter (fun s => (M s).arrival = true ∨ n < (M s).pos)).card ∧
    stateAfterRule b N (mjsqPosition n) Q₀ M m 1 ≤ N - n := by
  sorry

end PowerOfDUniversality.Diffusion

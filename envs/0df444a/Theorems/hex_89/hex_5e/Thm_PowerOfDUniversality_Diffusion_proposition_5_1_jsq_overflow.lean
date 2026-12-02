-- Prove2me | Theorems.hex_89.hex_5e.Thm_PowerOfDUniversality_Diffusion_proposition_5_1_jsq_overflow
-- name    : PowerOfDUniversality.Diffusion.proposition_5_1_jsq_overflow
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T14:36:17.180537+00:00
-- url     : https://prove2.me/theorems/895eee46-afd7-552e-85a1-c5c1d4fb9471
-- title:
--   Proof of Proposition 5.1: JSQ discards no task on $[0,t]$ with probability $\to1$
-- statement:
--   Let a Halfin–Whitt sequence of JSQ$(d(N))$ systems with $N$ servers be given, with buffer $b\ge2$, parameter $\beta>0$ and level $k\ge2$, under which the ordinary JSQ policy has the diffusion limit (2.4). Run the ordinary JSQ policy (every arrival joins a shortest queue) on the same primitives, and let $L^N(s)$ be its number of discarded tasks up to time $s$. Then for every $t\ge0$
--
--   $$
--   \lim_{N\to\infty}\mathbb P\bigl(L^N(t)>0\bigr)=\lim_{N\to\infty}\mathbb P\bigl(L^N(s)\ge1\ \text{for some } s\in[0,t]\bigr)=0 .
--   $$
--
--   An overflow under JSQ requires all $N$ servers to hold at least two tasks, i.e. $\bar Q^N_2=\sqrt N$, while $\bar Q^N_2$ is stochastically bounded on finite horizons. This is the negligible-overflow step in the proof of Proposition 5.1, which lets the buffer $b$ play no role in the diffusion limit.
--
--   **Formalization Note** The JSQ policy is the dispatch rule `jsqPosition`, S-coupled with the given systems; $L^N(s)$ is `lossAfterRule` evaluated at the number of clock events in $[0,s]$. The hypothesis that JSQ has the diffusion limit (2.4) is `JSQDiffusionLimitStatement`.
-- source:
--   Mukherjee, Borst, van Leeuwaarden & Whiting, Universality of Power-of-d Load Balancing in Many-Server Systems, arXiv:1612.00723v2, p. 32, proof of Proposition 5.1 (display: limsup P(L^N(t)>0) <= limsup P(sup_{s<=t} Q̄_2^N(s) = √N) = 0), Theorem 2.4 (pp. 7-8)

import Mathlib
import Definitions.hex_bc.hex_d1.Def_PowerOfDUniversality_Diffusion_HalfinWhitt
import Definitions.hex_2d.hex_89.Def_PowerOfDUniversality_Diffusion_Loss

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace PowerOfDUniversality.Diffusion

/-- **Under JSQ the cumulative overflow is negligible** (proof of Proposition 5.1, Mukherjee,
Borst, van Leeuwaarden & Whiting, arXiv:1612.00723v2, p. 32: "for any buffer capacity `b ≥ 2` ...
the cumulative overflow is negligible, i.e., for any `t ≥ 0`, `L^N(t) → 0` in probability";
`limsup P(L^N(t) > 0) ≤ limsup P(sup_{s ≤ t} Q̄_2^N(s) = √N) = 0`). For a Halfin–Whitt sequence
under which JSQ has the diffusion limit (2.4), the ordinary JSQ policy run on the same primitives
discards no task on `[0, t]` with probability tending to one. -/
theorem proposition_5_1_jsq_overflow (β : ℝ) (hβ : 0 < β) (b : ℕ∞) (hb : 2 ≤ b) (k : ℕ)
    (hk : 2 ≤ k) (ν : Measure (Fin k → ℝ)) (hJSQ : JSQDiffusionLimitStatement β b k ν)
    (d : ℕ → ℕ) (lam : ℕ → ℝ) {Ω : ℕ → Type} [∀ N, MeasurableSpace (Ω N)]
    (P : ∀ N, Measure (Ω N)) (Q₀ : ∀ N, Ω N → ℕ → ℕ) (E : ∀ N, Ω N → ℕ → ℝ)
    (M : ∀ N, Ω N → ℕ → Mark)
    (hseq : IsHWSequence β b k ν (fun N => N) d lam P Q₀ E M) (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun N => P N {ω | ∃ s ∈ Set.Icc 0 t, 1 ≤ lossAfterRule b N jsqPosition
      (Q₀ N ω) (M N ω) (BellWilliams2001.ThresholdPolicy.renewalCount
        (BellWilliams2001.ThresholdPolicy.partialSum (E N ω)) s).toNat}) atTop (𝓝 0) := by
  sorry

end PowerOfDUniversality.Diffusion

-- Prove2me | Theorems.hex_6a.hex_0f.Thm_PowerOfDUniversality_Diffusion_proposition_5_1_thinning_gap
-- name    : PowerOfDUniversality.Diffusion.proposition_5_1_thinning_gap
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T16:23:23.460371+00:00
-- url     : https://prove2.me/theorems/6a0fec19-69df-5e17-b216-cae298f5ecdd
-- title:
--   Thinning a uniformized clock: the time to the first kept event is $\mathrm{Exp}(p\rho)$
-- statement:
--   Let $E_1,E_2,\dots$ be i.i.d. exponential random variables with rate $\rho>0$, the interarrival times of a uniformized clock. Let $M_1,M_2,\dots$ be i.i.d. marks with law $\mu$ on a measurable space, independent of the clock. Fix a measurable set $K$ of marks with $p=\mu(K)>0$, the marks of the events that are **kept**, and let
--   $$\tau=\min\{r\ge1: M_r\in K\}$$
--   be the index of the first kept event ($\tau=0$ on the null event that no event is kept). Then the time until the first kept event,
--   $$E_1+E_2+\cdots+E_\tau ,$$
--   has the exponential distribution with rate $p\rho$.
--
--   This is the one-step form of the thinning property of the uniformized construction. In Claim (i) of the proof of Proposition 5.1, MJSQ$(n(N))$ with $N$ servers is driven by a clock of rate $\lambda+N$. Its departure marks at the $n$ ordered positions of the always idle servers are dummy events. Discarding them keeps a fraction $p=(\lambda+N-n)/(\lambda+N)$ of the events, so the kept events form a clock of rate $\lambda+\bar N$, $\bar N=N-n$: exactly the clock of the ordinary JSQ policy with $\bar N$ servers.
--
--   **Formalization Note** The clock and the marks live on the canonical product space $(\mathbb R^{\mathbb N},\mathrm{Exp}(\rho)^{\otimes\mathbb N})\times(\alpha^{\mathbb N},\mu^{\otimes\mathbb N})$; the statement identifies the pushforward law of $E_1+\cdots+E_\tau$.
-- source:
--   Mukherjee, Borst, van Leeuwaarden & Whiting, Universality of Power-of-d Load Balancing in Many-Server Systems, arXiv:1612.00723v2, p. 32, proof of Proposition 5.1, Claim (i) (MJSQ(n(N)) with N servers as JSQ with N-n(N) servers), and Section 3.2, p. 12 (MJSQ(n) 'uses only N-n(N) servers'; S-coupling)

import Mathlib

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace PowerOfDUniversality.Diffusion

/-- **Thinning of the uniformized clock** (used in Claim (i) of the proof of Proposition 5.1,
Mukherjee, Borst, van Leeuwaarden & Whiting, arXiv:1612.00723v2, p. 32: MJSQ(n(N)) with `N` servers
is JSQ with `N̄ = N − n(N)` servers once the dummy departures at the `n` idle servers are removed).
Let the clock interarrival times `E 1, E 2, …` be i.i.d. `Exp(ρ)` and the marks `M 1, M 2, …` be
i.i.d. with law `μ`, independent of the clock. Keep the events whose mark lies in a measurable set
`K` with `μ K > 0`. Then the time `E 1 + ⋯ + E τ` until the first kept event `τ` is exponential with
rate `μ(K) · ρ`. -/
theorem proposition_5_1_thinning_gap {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (K : Set α) (hK : MeasurableSet K) (ρ : ℝ) (hρ : 0 < ρ)
    (hp : 0 < μ K) :
    ((Measure.infinitePi fun _ : ℕ => ProbabilityTheory.expMeasure ρ).prod
        (Measure.infinitePi fun _ : ℕ => μ)).map
      (fun z => ∑ r ∈ Finset.Icc 1 (sInf {r : ℕ | 1 ≤ r ∧ z.2 r ∈ K}), z.1 r) =
      ProbabilityTheory.expMeasure ((μ K).toReal * ρ) := by sorry

end PowerOfDUniversality.Diffusion

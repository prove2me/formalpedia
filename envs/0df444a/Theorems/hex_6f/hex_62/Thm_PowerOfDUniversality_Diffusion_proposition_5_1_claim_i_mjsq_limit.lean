-- Prove2me | Theorems.hex_6f.hex_62.Thm_PowerOfDUniversality_Diffusion_proposition_5_1_claim_i_mjsq_limit
-- name    : PowerOfDUniversality.Diffusion.proposition_5_1_claim_i_mjsq_limit
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-01T14:50:10.61051+00:00
-- url     : https://prove2.me/theorems/6f62a173-225a-5662-8b3d-fa6ff4063c51
-- title:
--   Claim (i) of Proposition 5.1: MJSQ$(n(N))$ has the same diffusion limit as JSQ
-- statement:
--   Let a Halfin–Whitt sequence of JSQ$(d(N))$ systems with $N$ servers be given, with buffer $b\ge2$, parameter $\beta>0$ and level $k\ge2$, and assume that the ordinary JSQ policy has the diffusion limit (2.4) along every Halfin–Whitt sequence with these parameters. Let $n(N)$ satisfy
--
--   $$
--   \frac{n(N)}{\sqrt N}\to0 .
--   $$
--
--   Run, S-coupled on the same primitives, the MJSQ$(n(N))$ scheme, which sends every arrival to the $(n(N)+1)$-th ordered server, and the ordinary JSQ policy. Let $\bar Q^{M,N}$ and $\bar Q^{J,N}$ be their diffusion-scaled occupancy processes. Then MJSQ$(n(N))$ has the same diffusion limit as JSQ: the interleaved sequence
--
--   $$
--   \bar Q^{M,0},\ \bar Q^{J,0},\ \bar Q^{M,1},\ \bar Q^{J,1},\ \dots
--   $$
--
--   converges weakly in $D_{\ell^1}[0,\infty)$ to the solution of (2.4).
--
--   This is Claim (i) in the proof of Proposition 5.1. The paper observes that MJSQ$(n(N))$ with $N$ servers can be thought of as the ordinary JSQ policy with $\bar N=N-n(N)$ servers and arrival rate $\lambda(N)$, and that $(\bar N-\lambda(N))/\sqrt{\bar N}\to\beta$.
--
--   **Formalization Note** Weak convergence is in the coupling form `HasDiffusionLimit24`. The interleaving (index $j$ carries system $\lfloor j/2\rfloor$, MJSQ for even $j$ and JSQ for odd $j$) states that both sequences converge to one common limit, without a separate uniqueness-in-law statement for (2.4).
-- source:
--   Mukherjee, Borst, van Leeuwaarden & Whiting, Universality of Power-of-d Load Balancing in Many-Server Systems, arXiv:1612.00723v2, p. 32, proof of Proposition 5.1, Claim (i) ('the MJSQ(n(N)) scheme has the same diffusion limit as the ordinary JSQ policy'); MJSQ defined on p. 12; Theorem 2.4 (pp. 7-8)

import Mathlib
import Definitions.hex_bc.hex_d1.Def_PowerOfDUniversality_Diffusion_HalfinWhitt
import Definitions.hex_2d.hex_89.Def_PowerOfDUniversality_Diffusion_Loss

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace PowerOfDUniversality.Diffusion

/-- **Claim (i) in the proof of Proposition 5.1** (arXiv:1612.00723v2, p. 32): if
`n(N)/√N → 0`, the MJSQ(`n(N)`) scheme has the same diffusion limit as the ordinary JSQ policy.
Both are run S-coupled on the primitives of the given Halfin–Whitt sequence; "the same limit" is
expressed by the interleaved sequence MJSQ, JSQ, MJSQ, JSQ, … converging to (2.4). The paper's
argument: MJSQ(`n`) with `N` servers is the ordinary JSQ policy with `N̄ = N − n(N)` servers, and
`(N̄ − λ(N))/√N̄ → β`. -/
theorem proposition_5_1_claim_i_mjsq_limit (β : ℝ) (hβ : 0 < β) (b : ℕ∞) (hb : 2 ≤ b) (k : ℕ)
    (hk : 2 ≤ k) (ν : Measure (Fin k → ℝ)) (hJSQ : JSQDiffusionLimitStatement β b k ν)
    (d : ℕ → ℕ) (lam : ℕ → ℝ) {Ω : ℕ → Type} [∀ N, MeasurableSpace (Ω N)]
    (P : ∀ N, Measure (Ω N)) (Q₀ : ∀ N, Ω N → ℕ → ℕ) (E : ∀ N, Ω N → ℕ → ℝ)
    (M : ∀ N, Ω N → ℕ → Mark)
    (hseq : IsHWSequence β b k ν (fun N => N) d lam P Q₀ E M) (n : ℕ → ℕ)
    (hn : Tendsto (fun N : ℕ => (n N : ℝ) / Real.sqrt N) atTop (𝓝 0)) :
    HasDiffusionLimit24 (Ω := fun j => Ω (j / 2)) β k ν (fun j => P (j / 2))
      (fun j ω => if j % 2 = 0 then
        diffusionProcessRule b (j / 2) (mjsqPosition (n (j / 2))) (Q₀ (j / 2) ω) (E (j / 2) ω)
          (M (j / 2) ω)
      else diffusionProcessRule b (j / 2) jsqPosition (Q₀ (j / 2) ω) (E (j / 2) ω) (M (j / 2) ω)) := by
  sorry

end PowerOfDUniversality.Diffusion

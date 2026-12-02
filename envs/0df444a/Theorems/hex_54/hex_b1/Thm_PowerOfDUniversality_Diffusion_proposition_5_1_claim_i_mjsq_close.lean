-- Prove2me | Theorems.hex_54.hex_b1.Thm_PowerOfDUniversality_Diffusion_proposition_5_1_claim_i_mjsq_close
-- name    : PowerOfDUniversality.Diffusion.proposition_5_1_claim_i_mjsq_close
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-01T14:06:32.689926+00:00
-- url     : https://prove2.me/theorems/54b1b9b2-9e9f-5e13-af54-5131e8debc09
-- title:
--   Proof of Proposition 5.1, Claim (i): MJSQ$(n(N))$ and JSQ are close on the diffusion scale when $n(N)=o(\sqrt N)$
-- statement:
--   Let a Halfin–Whitt sequence of JSQ$(d(N))$ systems be given: system $N$ has $N$ servers, buffer $b\ge2$, arrival rate $\lambda(N)$ with $(N-\lambda(N))/\sqrt N\to\beta>0$, and initial states whose diffusion-scaled values $(\bar Q_1(0),\dots,\bar Q_k(0))$ converge in distribution to $\nu$ with $Q_{k+1}(0)=0$. Assume that the ordinary JSQ policy has the diffusion limit (2.4) along every Halfin–Whitt sequence of server counts. Let $n(N)$ satisfy
--   $$\frac{n(N)}{\sqrt N}\longrightarrow0 .$$
--   Run MJSQ$(n(N))$, which sends every task to the $(n(N)+1)$-th ordered server, and JSQ on the same primitives (S-coupling). Then for every $t\ge0$ and $\varepsilon>0$,
--   $$\mathbb P\Bigl(\sup_{s\in[0,t]}\bigl\|\bar Q^{\mathrm{MJSQ}(n(N))}(s)-\bar Q^{\mathrm{JSQ}}(s)\bigr\|_1\ge\varepsilon\Bigr)\longrightarrow0 .$$
--
--   This is Claim (i) of the proof of Proposition 5.1. MJSQ$(n(N))$ behaves as JSQ with $\bar N=N-n(N)$ servers and the same arrival rate, which satisfies the Halfin–Whitt condition with the same $\beta$ because $n(N)=o(\sqrt N)$. Hence it has the same diffusion limit as JSQ. The S-coupled pair is moreover ordered by Proposition 3.1, so the two processes are close in probability. Through Corollary 3.3 the claim extends to every scheme of the class CJSQ$(n(N))$.
--
--   **Formalization Note** The schemes are the mark-based rules `mjsqPosition (n N)` and `jsqPosition` run on the primitives of the given JSQ$(d)$ systems (`diffusionProcessRule`). Closeness is `CloseInProb`, with the supremum of the $\ell_1$ distance computed in $[0,\infty]$.
-- source:
--   Mukherjee, Borst, van Leeuwaarden & Whiting, Universality of Power-of-d Load Balancing in Many-Server Systems, arXiv:1612.00723v2, p. 32, proof of Proposition 5.1, Claims (i)-(ii) (MJSQ(n(N)) as JSQ with N-n(N) servers; negligible overflow L^N(t) -> 0; Corollary 3.3), and Theorem 2.4 (pp. 7-8)

import Mathlib
import Definitions.hex_bc.hex_d1.Def_PowerOfDUniversality_Diffusion_HalfinWhitt
import Definitions.hex_2d.hex_89.Def_PowerOfDUniversality_Diffusion_Loss

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace PowerOfDUniversality.Diffusion

/-- **Claim (i) of the proof of Proposition 5.1, in S-coupled form** (Mukherjee, Borst,
van Leeuwaarden & Whiting, arXiv:1612.00723v2, p. 32): if `n(N)/√N → 0` and JSQ has the
diffusion limit (2.4) along every Halfin–Whitt sequence, then MJSQ(n(N)) (every task to the
`(n(N)+1)`-th ordered server) and JSQ, run on the primitives of a Halfin–Whitt sequence of JSQ(d)
systems, differ negligibly on the diffusion scale: MJSQ(n(N)) is JSQ with `N − n(N)` servers, so
it has the same diffusion limit, and the two S-coupled systems are ordered (Proposition 3.1). -/
theorem proposition_5_1_claim_i_mjsq_close (β : ℝ) (hβ : 0 < β) (b : ℕ∞) (hb : 2 ≤ b) (k : ℕ)
    (hk : 2 ≤ k) (ν : Measure (Fin k → ℝ)) (hJSQ : JSQDiffusionLimitStatement β b k ν)
    (d : ℕ → ℕ) (lam : ℕ → ℝ) {Ω : ℕ → Type} [∀ N, MeasurableSpace (Ω N)]
    (P : ∀ N, Measure (Ω N)) (Q₀ : ∀ N, Ω N → ℕ → ℕ) (E : ∀ N, Ω N → ℕ → ℝ)
    (M : ∀ N, Ω N → ℕ → Mark)
    (hseq : IsHWSequence β b k ν (fun N => N) d lam P Q₀ E M) (n : ℕ → ℕ)
    (hn : Tendsto (fun N : ℕ => (n N : ℝ) / Real.sqrt N) atTop (𝓝 0)) :
    CloseInProb P
      (fun N ω => diffusionProcessRule b N (mjsqPosition (n N)) (Q₀ N ω) (E N ω) (M N ω))
      (fun N ω => diffusionProcessRule b N jsqPosition (Q₀ N ω) (E N ω) (M N ω)) := by
  sorry

end PowerOfDUniversality.Diffusion

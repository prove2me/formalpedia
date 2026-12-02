-- Prove2me | Theorems.hex_a1.hex_83.Thm_PowerOfDUniversality_Diffusion_proposition_5_1_claim_iii
-- name    : PowerOfDUniversality.Diffusion.proposition_5_1_claim_iii
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T08:41:14.827869+00:00
-- url     : https://prove2.me/theorems/a183b7d6-17af-57d2-af76-3a4207a3c3ef
-- title:
--   Proof of Proposition 5.1, Claim (iii): JSQ$(d(N))$ and JSQ$(n(N),d(N))$ are close on the diffusion scale
-- statement:
--   For each $N$ let a JSQ$(d(N))$ system with $N$ servers, buffer $b$ and arrival rate $\lambda(N)$ be given on a probability space by its primitives: initial occupancy vector, Poisson clock of rate $\lambda(N)+N$, and i.i.d. marks. Run on the **same** primitives (S-coupling) the scheme JSQ$(n(N),d(N))$, which follows the JSQ$(d(N))$ choice when it is one of the $n(N)+1$ lowest ordered servers and otherwise sends the task to the $(n(N)+1)$-th ordered server. Let $\bar Q^{d(N)}$ and $\bar Q^{(n(N),d(N))}$ be the diffusion-scaled occupancy processes of the two systems.
--
--   Assume that, for all large $N$, the system is a JSQ$(d(N))$ system and $\lambda(N)\le N$ (both hold in the Halfin–Whitt regime), and that
--   $$\sqrt N\Bigl(1-\frac{n(N)}{N}\Bigr)^{d(N)}\longrightarrow0 .$$
--   Then for every $t\ge0$ and $\varepsilon>0$,
--   $$\mathbb P\Bigl(\sup_{s\in[0,t]}\bigl\|\bar Q^{d(N)}(s)-\bar Q^{(n(N),d(N))}(s)\bigr\|_1\ge\varepsilon\Bigr)\longrightarrow0\qquad(N\to\infty).$$
--
--   This is Claim (iii) of the proof of Proposition 5.1: JSQ$(d(N))$ and JSQ$(n(N),d(N))$ have the same diffusion limit. With the choice $n(N)=N\log N/d(N)$, the hypothesis holds whenever $d(N)/(\sqrt N\log N)\to\infty$. Since JSQ$(n(N),d(N))$ belongs to the class CJSQ$(n(N))$ with $n(N)=o(\sqrt N)$, the remaining step of Proposition 5.1 is to compare that class with JSQ.
--
--   **Formalization Note** The statement is in the form `CloseInProb` of the definitions file: the supremum of the $\ell_1$ distance is computed in $[0,\infty]$, and the probability of a possibly non-measurable event is its outer measure.
-- source:
--   Mukherjee, Borst, van Leeuwaarden & Whiting, Universality of Power-of-d Load Balancing in Many-Server Systems, arXiv:1612.00723v2, p. 32, proof of Proposition 5.1, Claim (iii) and display (5.1); uses Propositions 3.5 and 3.6 (pp. 14–15)

import Mathlib
import Definitions.hex_3d.hex_50.Def_PowerOfDUniversality_Diffusion_Schemes

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace PowerOfDUniversality.Diffusion

/-- **Claim (iii) of the proof of Proposition 5.1** (Mukherjee, Borst, van Leeuwaarden & Whiting,
arXiv:1612.00723v2, p. 32): JSQ(d(N)) and the S-coupled JSQ(n(N), d(N)) scheme differ negligibly
on the diffusion scale. For JSQ(d(N)) systems with `N` servers (for all large `N`), arrival rates
`λ(N) ≤ N` (as in the Halfin–Whitt regime) and any `n(N)` with `√N (1 − n(N)/N)^{d(N)} → 0`, the
diffusion-scaled occupancy processes of JSQ(d(N)) and of JSQ(n(N), d(N)), run on the same
primitives, satisfy `P(sup_{s ≤ t} ‖Q̄^{d(N)}(s) − Q̄^{(n(N),d(N))}(s)‖₁ ≥ ε) → 0` for all
`t ≥ 0`, `ε > 0`. -/
theorem proposition_5_1_claim_iii (b : ℕ∞) (d : ℕ → ℕ) (lam : ℕ → ℝ) {Ω : ℕ → Type}
    [∀ N, MeasurableSpace (Ω N)] (P : ∀ N, Measure (Ω N)) (Q₀ : ∀ N, Ω N → ℕ → ℕ)
    (E : ∀ N, Ω N → ℕ → ℝ) (M : ∀ N, Ω N → ℕ → Mark) (n : ℕ → ℕ)
    (hsys : ∀ᶠ N in atTop, IsJSQdSystem (P N) N (d N) (lam N) b (Q₀ N) (E N) (M N))
    (hlam : ∀ᶠ N in atTop, lam N ≤ N)
    (hn : Tendsto (fun N : ℕ => Real.sqrt N * (1 - (n N : ℝ) / N) ^ d N) atTop (𝓝 0)) :
    CloseInProb P (fun N ω => diffusionProcess b N (Q₀ N ω) (E N ω) (M N ω))
      (fun N ω => diffusionProcessRule b N (jsqndPosition (n N)) (Q₀ N ω) (E N ω) (M N ω)) := by
  sorry

end PowerOfDUniversality.Diffusion

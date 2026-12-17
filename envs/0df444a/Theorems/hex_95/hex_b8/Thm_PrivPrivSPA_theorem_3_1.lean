-- Prove2me | Theorems.hex_95.hex_b8.Thm_PrivPrivSPA_theorem_3_1
-- name    : PrivPrivSPA.theorem_3_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:25:45.579956+00:00
-- url     : https://prove2.me/theorems/95b84fc1-6e1c-59b1-a9c4-caf693349dac
-- title:
--   Theorem 3.1 — full surplus extraction with an efficient equilibrium under private private information
-- statement:
--   Let $N\ge2$ and let $\lambda$ be a symmetric prior on $V^N$ whose maximum value $\max_iv_i$ is nondegenerate. Then there are a **private private** information structure $I$ and a Bayes Nash equilibrium $\sigma$ (mixed strategies in $\Sigma$) that is **efficient**, $\mathrm{WEL}(I,\sigma)=\overline{\mathrm{WEL}}$, and extracts the full surplus, $\mathrm{Rev}(I,\sigma)=\overline{\mathrm{WEL}}$.
--
--   Differences from the source:
--   - encoding: N bidders → bidders Fin N with hypothesis 2 ≤ N; reason: secmax of a single bid is undefined; the proofs work with N ≥ 2 ("for N ≥ 2", p. 47)
--   - reading: common discrete value space V ⊆ [0,1], v̄ = max V, prior λ ∈ Δ(V^N), symmetric → V countable (finite or countably infinite) with greatest element vbar, λ a PMF on Fin N → ℝ supported in V^N and invariant under permutations of coordinates (SymPrior); reason: "discrete" is read as countable; restricting to finite V would be a special case
--   - encoding: measurable signal spaces S_i; strategies measurable maps S_i → Δ(B), B = [0, v̄] → S : Fin N → Type with MeasurableSpace instances; strategies Markov kernels S_i → ℝ carried by [0, vbar] after every signal; reason: Lean convention; every measurable signal space (in Type) and every mixed strategy is covered
--   - encoding: bid restriction (p. 9): after any signal the bid is supported on [0, highest valuation in the posterior], i.e. never an amount sure to exceed the value → for almost every own signal s_i, bids b with posterior probability P(v_i ≥ b | s_i) = 0 get probability 0 (BidRestricted, posterior = conditional kernel of (s_i, v_i)); reason: the posterior is defined up to null sets of signals; "sure to be strictly greater than her value" is exactly posterior probability 0 of v_i ≥ b
--   - reading: Section 3 standing assumption, stated once (p. 9): max_i v_i nondegenerate → hypothesis hP : P.MaxNondegenerate (max v not constant on supp λ); reason: the section restricts to this case and footnote 11 says exact extraction fails otherwise
-- source:
--   Liu, Tang, Wang and Zhang, Private Private Information in Second-Price Auction, arXiv:2604.24530v2, Theorem 3.1, p. 9

import Mathlib
import Definitions.hex_06.hex_50.Def_PrivPrivSPA_Conditions

open MeasureTheory ProbabilityTheory

namespace PrivPrivSPA

/-- Liu, Tang, Wang and Zhang, *Private Private Information in Second-Price Auction*, arXiv:2604.24530v2, Theorem 3.1, p. 9.

Full surplus extraction with an efficient equilibrium under private private information
(Theorem 3.1). For `N ≥ 2` bidders and every symmetric prior whose maximum value `max_i v_i` is
nondegenerate, there are a private private information structure `I` and a Bayes Nash
equilibrium `σ` (mixed strategies into `[0, v̄]` obeying the p. 9 bid restriction) that is
efficient, `WEL(I,σ) = WEL̄`, and extracts full surplus, `Rev(I,σ) = WEL̄`.

**Formalization Note.** The nondegeneracy of `max_i v_i` is the Section 3 standing assumption
(p. 9 and footnote 11: in the degenerate case exact extraction with efficiency is impossible);
`N ≥ 2` makes `secmax` meaningful. Signal spaces are existential measurable spaces in `Type`. -/
theorem theorem_3_1 {N : ℕ} (hN : 2 ≤ N) (P : SymPrior N) (hP : P.MaxNondegenerate) :
    ∃ (S : Fin N → Type) (_ : ∀ i, MeasurableSpace (S i)) (I : InfoStructure P S)
      (σ : (i : Fin N) → MixedStrategy (S i)),
      I.IsPrivatePrivate ∧ I.IsBNE σ ∧ I.IsEfficient σ ∧ I.revenue σ = P.welMax := by sorry

end PrivPrivSPA

-- Prove2me | Theorems.hex_7a.hex_ac.Thm_PrivPrivSPA_lemma_D_1
-- name    : PrivPrivSPA.lemma_D_1
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T21:12:21.026764+00:00
-- url     : https://prove2.me/theorems/7aac73b5-3731-55d6-a62a-e2bb36adb3d1
-- title:
--   Lemma D.1 — truthful bidding is without loss of generality, preserving private privacy
-- statement:
--   For every information structure $I$ and every Bayes Nash equilibrium $\sigma$ there is an information structure $I^\dagger$ with real signals under which truthful bidding $\sigma^\dagger$ is a Bayes Nash equilibrium with $\mathrm{Rev}(I^\dagger,\sigma^\dagger)=\mathrm{Rev}(I,\sigma)$ and $\mathrm{BS}(I^\dagger,\sigma^\dagger)=\mathrm{BS}(I,\sigma)$; moreover $I^\dagger$ is private private whenever $I$ is.
--
--   Differences from the source:
--   - encoding: N bidders → bidders Fin N with hypothesis 2 ≤ N; reason: secmax of a single bid is undefined; the proofs work with N ≥ 2 ("for N ≥ 2", p. 47)
--   - reading: common discrete value space V ⊆ [0,1], v̄ = max V, prior λ ∈ Δ(V^N), symmetric → V countable (finite or countably infinite) with greatest element vbar, λ a PMF on Fin N → ℝ supported in V^N and invariant under permutations of coordinates (SymPrior); reason: "discrete" is read as countable; restricting to finite V would be a special case
--   - encoding: measurable signal spaces S_i; strategies measurable maps S_i → Δ(B), B = [0, v̄] → S : Fin N → Type with MeasurableSpace instances; strategies Markov kernels S_i → ℝ carried by [0, vbar] after every signal; reason: Lean convention; every measurable signal space (in Type) and every mixed strategy is covered
--   - encoding: bid restriction (p. 9): after any signal the bid is supported on [0, highest valuation in the posterior], i.e. never an amount sure to exceed the value → for almost every own signal s_i, bids b with posterior probability P(v_i ≥ b | s_i) = 0 get probability 0 (BidRestricted, posterior = conditional kernel of (s_i, v_i)); reason: the posterior is defined up to null sets of signals; "sure to be strictly greater than her value" is exactly posterior probability 0 of v_i ≥ b
--   - encoding: truthful bidding σ_i(s_i) = s_i → truthful N vbar: δ of the signal projected onto [0, vbar]; reason: equal to δ_{s_i} whenever s_i ∈ [0, v̄], which holds almost surely here; makes it a strategy into B after every real signal
--   - encoding: "if I is private private, then I† can be chosen to be private private" → one I† with (I private private → I† private private); reason: equivalent: if I is private private take the private private I†, otherwise any I†
-- source:
--   Liu, Tang, Wang and Zhang, Private Private Information in Second-Price Auction, arXiv:2604.24530v2, Lemma D.1, p. 36

import Mathlib
import Definitions.hex_90.hex_7a.Def_PrivPrivSPA_Game

open MeasureTheory ProbabilityTheory

namespace PrivPrivSPA

/-- Liu, Tang, Wang and Zhang, *Private Private Information in Second-Price Auction*, arXiv:2604.24530v2, Lemma D.1, p. 36.

Revelation principle for bids (Lemma D.1). For every information structure `I` and every
Bayes Nash equilibrium `σ` there is an information structure `I†` with real signals under which
truthful bidding is a Bayes Nash equilibrium with `Rev(I†,σ†) = Rev(I,σ)` and
`BS(I†,σ†) = BS(I,σ)`; moreover `I†` can be chosen private private whenever `I` is.

**Formalization Note.** The "moreover" clause is the implication inside the existential; this
is equivalent to the printed form (if `I` is private private take the private private `I†`,
otherwise any). Signals of `I†` are bids, real numbers in `[0, v̄]`; truthful bidding is
`truthful N v̄`. -/
theorem lemma_D_1 {N : ℕ} (hN : 2 ≤ N) (P : SymPrior N) (S : Fin N → Type)
    [∀ i, MeasurableSpace (S i)] (I : InfoStructure P S) (σ : (i : Fin N) → MixedStrategy (S i))
    (hσ : I.IsBNE σ) :
    ∃ I' : RealInfo P, I'.IsBNE (truthful N P.vbar) ∧
      I'.revenue (truthful N P.vbar) = I.revenue σ ∧
      I'.surplus (truthful N P.vbar) = I.surplus σ ∧
      (I.IsPrivatePrivate → I'.IsPrivatePrivate) := by sorry

end PrivPrivSPA

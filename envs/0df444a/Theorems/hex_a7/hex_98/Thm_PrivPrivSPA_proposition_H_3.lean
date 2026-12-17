-- Prove2me | Theorems.hex_a7.hex_98.Thm_PrivPrivSPA_proposition_H_3
-- name    : PrivPrivSPA.proposition_H_3
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T21:14:35.239952+00:00
-- url     : https://prove2.me/theorems/a798e3b1-dcfa-51c9-8700-16da3b3f7190
-- title:
--   Proposition H.3 — maximum bidders' surplus under general information
-- statement:
--   There are an information structure $I$ and an equilibrium $\sigma$ with $\mathrm{BS}(I,\sigma)=\overline{\mathrm{WEL}}$.
--
--   Differences from the source:
--   - encoding: N bidders → bidders Fin N with hypothesis 2 ≤ N; reason: secmax of a single bid is undefined; the proofs work with N ≥ 2 ("for N ≥ 2", p. 47)
--   - reading: common discrete value space V ⊆ [0,1], v̄ = max V, prior λ ∈ Δ(V^N), symmetric → V countable (finite or countably infinite) with greatest element vbar, λ a PMF on Fin N → ℝ supported in V^N and invariant under permutations of coordinates (SymPrior); reason: "discrete" is read as countable; restricting to finite V would be a special case
--   - encoding: measurable signal spaces S_i; strategies measurable maps S_i → Δ(B), B = [0, v̄] → S : Fin N → Type with MeasurableSpace instances; strategies Markov kernels S_i → ℝ carried by [0, vbar] after every signal; reason: Lean convention; every measurable signal space (in Type) and every mixed strategy is covered
--   - encoding: bid restriction (p. 9): after any signal the bid is supported on [0, highest valuation in the posterior], i.e. never an amount sure to exceed the value → for almost every own signal s_i, bids b with posterior probability P(v_i ≥ b | s_i) = 0 get probability 0 (BidRestricted, posterior = conditional kernel of (s_i, v_i)); reason: the posterior is defined up to null sets of signals; "sure to be strictly greater than her value" is exactly posterior probability 0 of v_i ≥ b
-- source:
--   Liu, Tang, Wang and Zhang, Private Private Information in Second-Price Auction, arXiv:2604.24530v2, Proposition H.3, p. 56

import Mathlib
import Definitions.hex_90.hex_7a.Def_PrivPrivSPA_Game

open MeasureTheory ProbabilityTheory

namespace PrivPrivSPA

/-- Liu, Tang, Wang and Zhang, *Private Private Information in Second-Price Auction*, arXiv:2604.24530v2, Proposition H.3, p. 56.

Maximum bidders' surplus under general information (Proposition H.3). There are an
information structure and an equilibrium with `BS(I,σ) = WEL̄`.

**Formalization Note.** General information structures; the equilibrium is in the model's
restricted class `Σ_i`. -/
theorem proposition_H_3 {N : ℕ} (hN : 2 ≤ N) (P : SymPrior N) :
    ∃ (S : Fin N → Type) (_ : ∀ i, MeasurableSpace (S i)) (I : InfoStructure P S)
      (σ : (i : Fin N) → MixedStrategy (S i)),
      I.IsBNE σ ∧ I.surplus σ = P.welMax := by sorry

end PrivPrivSPA

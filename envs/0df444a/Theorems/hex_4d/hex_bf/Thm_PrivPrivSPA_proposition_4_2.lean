-- Prove2me | Theorems.hex_4d.hex_bf.Thm_PrivPrivSPA_proposition_4_2
-- name    : PrivPrivSPA.proposition_4_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:12:28.230513+00:00
-- url     : https://prove2.me/theorems/4dbfe462-f84b-5e65-9833-f273b667aa6d
-- title:
--   Proposition 4.2 — when bidders' surplus can approach the maximal welfare
-- statement:
--   For every $\varepsilon>0$ there are a private private information structure and an efficient equilibrium $\sigma$ with $\mathrm{BS}(I,\sigma)\ge\overline{\mathrm{WEL}}-\varepsilon$ **if and only if** every $v\in\mathrm{supp}(\lambda)$ is a common value or has some bidder $i$ with $v_i>0$ and $v_{-i}\equiv0$.
--
--   Differences from the source:
--   - encoding: N bidders → bidders Fin N with hypothesis 2 ≤ N; reason: secmax of a single bid is undefined; the proofs work with N ≥ 2 ("for N ≥ 2", p. 47)
--   - reading: common discrete value space V ⊆ [0,1], v̄ = max V, prior λ ∈ Δ(V^N), symmetric → V countable (finite or countably infinite) with greatest element vbar, λ a PMF on Fin N → ℝ supported in V^N and invariant under permutations of coordinates (SymPrior); reason: "discrete" is read as countable; restricting to finite V would be a special case
--   - encoding: measurable signal spaces S_i; strategies measurable maps S_i → Δ(B), B = [0, v̄] → S : Fin N → Type with MeasurableSpace instances; strategies Markov kernels S_i → ℝ carried by [0, vbar] after every signal; reason: Lean convention; every measurable signal space (in Type) and every mixed strategy is covered
--   - encoding: bid restriction (p. 9): after any signal the bid is supported on [0, highest valuation in the posterior], i.e. never an amount sure to exceed the value → for almost every own signal s_i, bids b with posterior probability P(v_i ≥ b | s_i) = 0 get probability 0 (BidRestricted, posterior = conditional kernel of (s_i, v_i)); reason: the posterior is defined up to null sets of signals; "sure to be strictly greater than her value" is exactly posterior probability 0 of v_i ≥ b
-- source:
--   Liu, Tang, Wang and Zhang, Private Private Information in Second-Price Auction, arXiv:2604.24530v2, Proposition 4.2, p. 22

import Mathlib
import Definitions.hex_90.hex_7a.Def_PrivPrivSPA_Game

open MeasureTheory ProbabilityTheory

namespace PrivPrivSPA

/-- Liu, Tang, Wang and Zhang, *Private Private Information in Second-Price Auction*, arXiv:2604.24530v2, Proposition 4.2, p. 22.

When bidders' surplus can approach the maximal welfare (Proposition 4.2). For every
`ε > 0` there are a private private structure and an efficient equilibrium with
`BS(I,σ) ≥ WEL̄ − ε` if and only if every profile in `supp(λ)` is a common value or has exactly
one bidder with a positive value and all others zero.

**Formalization Note.** Both directions are stated; the left side ranges over all measurable
signal spaces in `Type`. -/
theorem proposition_4_2 {N : ℕ} (hN : 2 ≤ N) (P : SymPrior N) :
    (∀ ε : ℝ, 0 < ε →
      ∃ (S : Fin N → Type) (_ : ∀ i, MeasurableSpace (S i)) (I : InfoStructure P S)
      (σ : (i : Fin N) → MixedStrategy (S i)),
        I.IsPrivatePrivate ∧ I.IsBNE σ ∧ I.IsEfficient σ ∧ P.welMax - ε ≤ I.surplus σ) ↔
      P.CommonOrSinglePositive := by sorry

end PrivPrivSPA

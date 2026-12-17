-- Prove2me | Theorems.hex_68.hex_b4.Thm_PrivPrivSPA_proposition_H_5
-- name    : PrivPrivSPA.proposition_H_5
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T21:15:41.007938+00:00
-- url     : https://prove2.me/theorems/68b49931-df05-5544-a0df-34a34dc07873
-- title:
--   Proposition H.5 (corrected: strategies need not obey the bid restriction) — minimum revenue with zero bidders' surplus
-- statement:
--   There are an information structure $I$ and an equilibrium $\sigma$ over all strategies into $[0,\bar v]$ with $\mathrm{Rev}(I,\sigma)=\underline{\mathrm{WEL}}$ and $\mathrm{BS}(I,\sigma)=0$.
--
--   Differences from the source:
--   - encoding: N bidders → bidders Fin N with hypothesis 2 ≤ N; reason: secmax of a single bid is undefined; the proofs work with N ≥ 2 ("for N ≥ 2", p. 47)
--   - reading: common discrete value space V ⊆ [0,1], v̄ = max V, prior λ ∈ Δ(V^N), symmetric → V countable (finite or countably infinite) with greatest element vbar, λ a PMF on Fin N → ℝ supported in V^N and invariant under permutations of coordinates (SymPrior); reason: "discrete" is read as countable; restricting to finite V would be a special case
--   - encoding: measurable signal spaces S_i; strategies measurable maps S_i → Δ(B), B = [0, v̄] → S : Fin N → Type with MeasurableSpace instances; strategies Markov kernels S_i → ℝ carried by [0, vbar] after every signal; reason: Lean convention; every measurable signal space (in Type) and every mixed strategy is covered
--   - correction: equilibrium in the model's class Σ_i (bid restriction of p. 9) → IsBNEUnrestricted: equilibrium over all strategies into [0, vbar]; reason: the construction (p. 59) makes the lowest-value bidder bid v̄, sure to exceed her value when her posterior lies below v̄; under the restriction the claim is false (DISPROOF.md: λ uniform on {(1,0),(0,1)}, where no restricted equilibrium has welfare WEL̲ = 0)
-- source:
--   Liu, Tang, Wang and Zhang, Private Private Information in Second-Price Auction, arXiv:2604.24530v2, Proposition H.5, p. 58

import Mathlib
import Definitions.hex_90.hex_7a.Def_PrivPrivSPA_Game

open MeasureTheory ProbabilityTheory

namespace PrivPrivSPA

/-- Liu, Tang, Wang and Zhang, *Private Private Information in Second-Price Auction*, arXiv:2604.24530v2, Proposition H.5, p. 58.

Minimum revenue with zero bidders' surplus (Proposition H.5, corrected: strategies need not
obey the p. 9 bid restriction). There are an information structure and an equilibrium over all
strategies into `[0, v̄]` with `Rev(I,σ) = WEL̲` and `BS(I,σ) = 0`.

**Formalization Note.** As in Proposition H.4, the designated lowest-value bidder bids `v̄`
(p. 59); with the restriction the claim is false for `λ` uniform on `{(1,0),(0,1)}`
(`DISPROOF.md`). The corrected statement uses `IsBNEUnrestricted`. -/
theorem proposition_H_5 {N : ℕ} (hN : 2 ≤ N) (P : SymPrior N) :
    ∃ (S : Fin N → Type) (_ : ∀ i, MeasurableSpace (S i)) (I : InfoStructure P S)
      (σ : (i : Fin N) → MixedStrategy (S i)),
      I.IsBNEUnrestricted σ ∧ I.revenue σ = P.welMin ∧ I.surplus σ = 0 := by sorry

end PrivPrivSPA

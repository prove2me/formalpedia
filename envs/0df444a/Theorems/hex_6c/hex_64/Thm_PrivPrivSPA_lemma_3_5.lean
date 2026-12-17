-- Prove2me | Theorems.hex_6c.hex_64.Thm_PrivPrivSPA_lemma_3_5
-- name    : PrivPrivSPA.lemma_3_5
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:25:27.293994+00:00
-- url     : https://prove2.me/theorems/6c64d6e3-c7de-580f-8cc1-03a168f1355b
-- title:
--   Lemma 3.5 — local coupling for a designated winner
-- statement:
--   Assume $\max_iv_i$ is nondegenerate. There is an interval $(a,b)$, $0\le a<b\le\bar v$, such that for every bidder $i$ there is a probability measure $\pi^{(i)}$ on $V(i)\times\bar S(i)$ with (1) value-marginal $\hat\lambda^{(i)}$, (2) signal-marginal $\phi^{(i)}$, (3) $\mathbb E_{\pi^{(i)}}[v_i\mid s]=\mathrm{secmax}(s)$ for almost every $s\in\bar S(i)$; in particular No-Rent Winner and Winner-Dominance hold at almost every $s\in\hat S(i)$.
--
--   Differences from the source:
--   - encoding: N bidders → bidders Fin N with hypothesis 2 ≤ N; reason: secmax of a single bid is undefined; the proofs work with N ≥ 2 ("for N ≥ 2", p. 47)
--   - reading: common discrete value space V ⊆ [0,1], v̄ = max V, prior λ ∈ Δ(V^N), symmetric → V countable (finite or countably infinite) with greatest element vbar, λ a PMF on Fin N → ℝ supported in V^N and invariant under permutations of coordinates (SymPrior); reason: "discrete" is read as countable; restricting to finite V would be a special case
--   - reading: Section 3 standing assumption, stated once (p. 9): max_i v_i nondegenerate → hypothesis hP : P.MaxNondegenerate (max v not constant on supp λ); reason: the section restricts to this case and footnote 11 says exact extraction fails otherwise
--   - reading: posterior conditions for every signal profile s → for almost every signal profile (with respect to the signal law), via the conditional kernel postOf; reason: posteriors (regular conditional laws) are defined only up to null sets of signal profiles
--   - encoding: E_π(i)[v_i | s], posterior of π(i) → interim (postOf ρ) s i, the mean of the conditional kernel of ρ given the signal profile; reason: Lean convention for regular conditional distributions
-- source:
--   Liu, Tang, Wang and Zhang, Private Private Information in Second-Price Auction, arXiv:2604.24530v2, Lemma 3.5, p. 18

import Mathlib
import Definitions.hex_06.hex_50.Def_PrivPrivSPA_Conditions

open MeasureTheory ProbabilityTheory

namespace PrivPrivSPA

/-- Liu, Tang, Wang and Zhang, *Private Private Information in Second-Price Auction*, arXiv:2604.24530v2, Lemma 3.5, p. 18.

Local coupling for a designated winner (Lemma 3.5). There is an interval `(a, b)`,
`0 ≤ a < b ≤ v̄`, such that for every bidder `i` there is a probability measure `π^{(i)}` on
`V(i) × S̄(i)` with (1) value-marginal the tie-weighted law `λ̂^{(i)}`, (2) signal-marginal the
uniform law `ϕ^{(i)}` on `S̄(i)`, (3) `E_{π^{(i)}}[v_i | s] = secmax(s)` for (almost) every
`s ∈ S̄(i)`; in particular No-Rent Winner and Winner-Dominance hold at (almost) every
`s ∈ Ŝ(i)`.

**Formalization Note.** Conditional expectations are taken under the posterior kernel
`postOf π^{(i)}`, defined up to null sets, so (3) and the "in particular" clause hold for
`ϕ^{(i)}`-almost every `s`. Section 3's nondegeneracy of `max_i v_i` is a hypothesis (the proof
needs `v̂` strictly inside the support range, p. 28); `N ≥ 2`. -/
theorem lemma_3_5 {N : ℕ} (hN : 2 ≤ N) (P : SymPrior N) (hP : P.MaxNondegenerate) :
    ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ P.vbar ∧
      ∀ i : Fin N, ∃ (ρ : Measure ((Fin N → ℝ) × (Fin N → ℝ))) (_ : IsProbabilityMeasure ρ),
        ρ (winSet i ×ˢ sbar a b i)ᶜ = 0 ∧
        ρ.map Prod.fst = tieWeightedLaw P i ∧
        ρ.map Prod.snd = phiWin a b i ∧
        (∀ᵐ s ∂(phiWin a b i), interim (postOf ρ) s i = secmax s) ∧
        (∀ᵐ s ∂(phiWin a b i), s ∈ shat a b i →
          ∀ j, WDAt (postOf ρ s) s j ∧ NRWAt (postOf ρ s) s j) := by sorry

end PrivPrivSPA

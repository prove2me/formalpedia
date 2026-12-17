-- Prove2me | Theorems.hex_b3.hex_f7.Thm_PrivPrivSPA_lemma_3_6
-- name    : PrivPrivSPA.lemma_3_6
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:25:56.209557+00:00
-- url     : https://prove2.me/theorems/b3f7ef13-5ce3-5999-8cf5-3baa2101e929
-- title:
--   Lemma 3.6 (corrected: permutation invariance needs an equivariant family) — global construction from local couplings
-- statement:
--   Let $0\le a<b\le\bar v$ and for each bidder $i$ let $\hat\pi^{(i)}$ be a probability measure on $V(i)\times\bar S(i)$ with the three properties of Lemma 3.5. Then $\hat\pi=\frac1N\sum_i\hat\pi^{(i)}$ is an information structure for $\lambda$ that is private private with uniform signal marginals on $(a,b)$, and No-Rent Winner and Winner-Dominance hold at almost every $s\in\bigcup_i\hat S(i)$. If moreover the family is equivariant, $(\xi\cdot)_*\hat\pi^{(i)}=\hat\pi^{(\xi^{-1}(i))}$ for every permutation $\xi$, then $\hat\pi$ is a symmetric private private information structure.
--
--   Differences from the source:
--   - encoding: N bidders → bidders Fin N with hypothesis 2 ≤ N; reason: secmax of a single bid is undefined; the proofs work with N ≥ 2 ("for N ≥ 2", p. 47)
--   - reading: common discrete value space V ⊆ [0,1], v̄ = max V, prior λ ∈ Δ(V^N), symmetric → V countable (finite or countably infinite) with greatest element vbar, λ a PMF on Fin N → ℝ supported in V^N and invariant under permutations of coordinates (SymPrior); reason: "discrete" is read as countable; restricting to finite V would be a special case
--   - reading: posterior conditions for every signal profile s → for almost every signal profile (with respect to the signal law), via the conditional kernel postOf; reason: posteriors (regular conditional laws) are defined only up to null sets of signal profiles
--   - encoding: E_π(i)[v_i | s], posterior of π(i) → interim (postOf ρ) s i, the mean of the conditional kernel of ρ given the signal profile; reason: Lean convention for regular conditional distributions
--   - reading: common signal space with uniform marginals (Definition 3.1) → real signals, uniform on a common interval (a, b) with 0 ≤ a < b ≤ vbar (IsSymPP); reason: Section 3.2 (p. 16) fixes the signal space S̄ = (s̲, s̄), s̲, s̄ ∈ [0, max V]; "uniform" needs such a reference set
--   - correction: conclusion: π̂ is symmetric (permutation invariant) for every family satisfying the three properties → permutation invariance concluded under the added premise that the family is equivariant; all other conclusions unconditional; reason: the three properties leave the conditional law of v_{-i} free; DISPROOF.md gives two valid couplings whose average is not permutation invariant; the proof (p. 29) builds π̂(i) by permuting π̂(1), which is this premise
-- source:
--   Liu, Tang, Wang and Zhang, Private Private Information in Second-Price Auction, arXiv:2604.24530v2, Lemma 3.6, p. 18

import Mathlib
import Definitions.hex_06.hex_50.Def_PrivPrivSPA_Conditions

open MeasureTheory ProbabilityTheory

namespace PrivPrivSPA

/-- Liu, Tang, Wang and Zhang, *Private Private Information in Second-Price Auction*, arXiv:2604.24530v2, Lemma 3.6, p. 18.

Global construction from local couplings (Lemma 3.6, corrected: permutation invariance
needs an equivariant family). Let `(a, b) ⊆ [0, v̄]` and, for each bidder `i`, let `π̂^{(i)}` be a
probability measure on `V(i) × S̄(i)` with the three properties of Lemma 3.5. Then
`π̂ = (1/N) Σ_i π̂^{(i)}` is an information structure for the prior (its value-marginal is `λ`)
that is private private with uniform signal marginals on `(a, b)`, and under which No-Rent Winner
and Winner-Dominance hold at almost every `s ∈ ∪_i Ŝ(i)`. If moreover the family is equivariant,
`(ξ·)_* π̂^{(i)} = π̂^{(ξ⁻¹ i)}` for every permutation `ξ`, then `π̂` is symmetric private private.

**Formalization Note.** Permutation invariance (Definition 3.1 (3)) does not follow from the
three properties alone: they leave the conditional law of `v_{-i}` free, and choosing
`π̂^{(2)}` as the swap of a different coupling than `π̂^{(1)}` breaks invariance
(`DISPROOF.md`). The proof (p. 29) builds `π̂^{(i)}` by permuting `π̂^{(1)}`, which is the added
equivariance premise; every other conclusion is unconditional. -/
theorem lemma_3_6 {N : ℕ} (hN : 2 ≤ N) (P : SymPrior N) (a b : ℝ) (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ P.vbar) (ρ : Fin N → Measure ((Fin N → ℝ) × (Fin N → ℝ)))
    [∀ i, IsProbabilityMeasure (ρ i)]
    (hsupp : ∀ i, ρ i (winSet i ×ˢ sbar a b i)ᶜ = 0)
    (h1 : ∀ i, (ρ i).map Prod.fst = tieWeightedLaw P i)
    (h2 : ∀ i, (ρ i).map Prod.snd = phiWin a b i)
    (h3 : ∀ i, ∀ᵐ s ∂(phiWin a b i), interim (postOf (ρ i)) s i = secmax s) :
    ∃ I : RealInfo P, I.π = (N : ENNReal)⁻¹ • ∑ i, ρ i ∧
      I.IsPrivatePrivate ∧ (∀ i, I.sigMarg i = uniformIoo a b) ∧
      (∀ᵐ s ∂I.sigLaw, ∀ i, s ∈ shat a b i →
        ∀ j, WDAt (postOf I.π s) s j ∧ NRWAt (postOf I.π s) s j) ∧
      ((∀ (ξ : Equiv.Perm (Fin N)) (i : Fin N),
          (ρ i).map (fun p => (p.1 ∘ ξ, p.2 ∘ ξ)) = ρ (ξ⁻¹ i)) → IsSymPP I.π a b) := by sorry

end PrivPrivSPA

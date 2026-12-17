-- Prove2me | Theorems.hex_50.hex_03.Thm_PrivPrivSPA_theorem_5_1
-- name    : PrivPrivSPA.theorem_5_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:13:01.117163+00:00
-- url     : https://prove2.me/theorems/50030462-af30-58bf-977b-6977b1179d24
-- title:
--   Theorem 5.1 (corrected: B = 0 needs a nondegenerate maximum or common values) — efficient splits under Proposition 4.2's condition
-- statement:
--   Suppose $\lambda$ satisfies Proposition 4.2's condition and let $\varepsilon>0$. For every $(B,R)\in\mathbb R_+^2$ with $B+R=\overline{\mathrm{WEL}}$ and $B\le\overline{\mathrm{WEL}}-\varepsilon$, provided $B>0$, or $\max_iv_i$ is nondegenerate, or every support profile is a common value, there are a private private information structure and an efficient equilibrium $\sigma$ with $\mathrm{Rev}(I,\sigma)=R$ and $\mathrm{BS}(I,\sigma)=B$.
--
--   Differences from the source:
--   - encoding: N bidders → bidders Fin N with hypothesis 2 ≤ N; reason: secmax of a single bid is undefined; the proofs work with N ≥ 2 ("for N ≥ 2", p. 47)
--   - reading: common discrete value space V ⊆ [0,1], v̄ = max V, prior λ ∈ Δ(V^N), symmetric → V countable (finite or countably infinite) with greatest element vbar, λ a PMF on Fin N → ℝ supported in V^N and invariant under permutations of coordinates (SymPrior); reason: "discrete" is read as countable; restricting to finite V would be a special case
--   - encoding: measurable signal spaces S_i; strategies measurable maps S_i → Δ(B), B = [0, v̄] → S : Fin N → Type with MeasurableSpace instances; strategies Markov kernels S_i → ℝ carried by [0, vbar] after every signal; reason: Lean convention; every measurable signal space (in Type) and every mixed strategy is covered
--   - encoding: bid restriction (p. 9): after any signal the bid is supported on [0, highest valuation in the posterior], i.e. never an amount sure to exceed the value → for almost every own signal s_i, bids b with posterior probability P(v_i ≥ b | s_i) = 0 get probability 0 (BidRestricted, posterior = conditional kernel of (s_i, v_i)); reason: the posterior is defined up to null sets of signals; "sure to be strictly greater than her value" is exactly posterior probability 0 of v_i ≥ b
--   - correction: every (B, R) ≥ 0 with B + R = WEL̄ and B ≤ WEL̄ − ε → added premise: 0 < B, or max_i v_i nondegenerate, or every support profile a common value; reason: excluded: B = 0 for a prior with constant max_i v_i and a non-common support profile, where the claim is false (DISPROOF.md: λ uniform on {(1,0),(0,1)}, (B,R) = (0,1): Rev = 1 forces both bids to be 1 and uniform tie-breaking gives welfare 1/2); Appendix E (p. 38) and footnote 11 say the same; the proof reaches only Rev ∈ (0, WEL̄) (p. 33)
-- source:
--   Liu, Tang, Wang and Zhang, Private Private Information in Second-Price Auction, arXiv:2604.24530v2, Theorem 5.1, p. 23

import Mathlib
import Definitions.hex_90.hex_7a.Def_PrivPrivSPA_Game

open MeasureTheory ProbabilityTheory

namespace PrivPrivSPA

/-- Liu, Tang, Wang and Zhang, *Private Private Information in Second-Price Auction*, arXiv:2604.24530v2, Theorem 5.1, p. 23.

Every efficient split is implementable under Proposition 4.2's prior condition
(Theorem 5.1, corrected: `B = 0` needs `0 < B`, a nondegenerate maximum, or common values). If
the prior satisfies Proposition 4.2's condition, then for every `ε > 0` and every `(B, R) ≥ 0`
with `B + R = WEL̄` and `B ≤ WEL̄ − ε` there are a private private structure and an efficient
equilibrium with `Rev(I,σ) = R` and `BS(I,σ) = B`, provided `B > 0`, or `max_i v_i` is
nondegenerate, or every profile in `supp(λ)` is a common value.

**Formalization Note.** The added disjunction `hfix` excludes exactly `B = 0` for a prior with
constant `max_i v_i` and a support profile that is not a common value; there the claim is false
(`DISPROOF.md`: `λ` uniform on `{(1,0),(0,1)}`, `(B,R) = (0,1)`: `Rev = 1` forces both bids to
equal `1`, uniform tie-breaking then gives welfare `1/2`). -/
theorem theorem_5_1 {N : ℕ} (hN : 2 ≤ N) (P : SymPrior N) (hP : P.CommonOrSinglePositive)
    (ε : ℝ) (hε : 0 < ε) (B R : ℝ) (hB : 0 ≤ B) (hR : 0 ≤ R) (hsum : B + R = P.welMax)
    (hBle : B ≤ P.welMax - ε)
    (hfix : 0 < B ∨ P.MaxNondegenerate ∨ ∀ v ∈ P.pmf.support, ∀ i j, v i = v j) :
    ∃ (S : Fin N → Type) (_ : ∀ i, MeasurableSpace (S i)) (I : InfoStructure P S)
      (σ : (i : Fin N) → MixedStrategy (S i)),
      I.IsPrivatePrivate ∧ I.IsBNE σ ∧ I.IsEfficient σ ∧ I.revenue σ = R ∧
        I.surplus σ = B := by sorry

end PrivPrivSPA

-- Prove2me | Theorems.hex_7f.hex_5d.Thm_PrivPrivSPA_proposition_3_4
-- name    : PrivPrivSPA.proposition_3_4
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T21:25:38.239484+00:00
-- url     : https://prove2.me/theorems/7f5dd75b-63e1-5ab5-b0e6-fb9757bb261e
-- title:
--   Proposition 3.4 — a symmetric private private structure with Winner-Dominance and No-Rent Winner
-- statement:
--   Assume $\max_iv_i$ is nondegenerate. There is a symmetric private private information structure, with common signal space an interval $(a,b)\subseteq[0,\bar v]$, that satisfies Winner-Dominance and No-Rent Winner (at almost every signal profile).
--
--   Differences from the source:
--   - encoding: N bidders → bidders Fin N with hypothesis 2 ≤ N; reason: secmax of a single bid is undefined; the proofs work with N ≥ 2 ("for N ≥ 2", p. 47)
--   - reading: common discrete value space V ⊆ [0,1], v̄ = max V, prior λ ∈ Δ(V^N), symmetric → V countable (finite or countably infinite) with greatest element vbar, λ a PMF on Fin N → ℝ supported in V^N and invariant under permutations of coordinates (SymPrior); reason: "discrete" is read as countable; restricting to finite V would be a special case
--   - reading: Section 3 standing assumption, stated once (p. 9): max_i v_i nondegenerate → hypothesis hP : P.MaxNondegenerate (max v not constant on supp λ); reason: the section restricts to this case and footnote 11 says exact extraction fails otherwise
--   - reading: posterior conditions for every signal profile s → for almost every signal profile (with respect to the signal law), via the conditional kernel postOf; reason: posteriors (regular conditional laws) are defined only up to null sets of signal profiles
--   - reading: common signal space with uniform marginals (Definition 3.1) → real signals, uniform on a common interval (a, b) with 0 ≤ a < b ≤ vbar (IsSymPP); reason: Section 3.2 (p. 16) fixes the signal space S̄ = (s̲, s̄), s̲, s̄ ∈ [0, max V]; "uniform" needs such a reference set
-- source:
--   Liu, Tang, Wang and Zhang, Private Private Information in Second-Price Auction, arXiv:2604.24530v2, Proposition 3.4, p. 15

import Mathlib
import Definitions.hex_06.hex_50.Def_PrivPrivSPA_Conditions

open MeasureTheory ProbabilityTheory

namespace PrivPrivSPA

/-- Liu, Tang, Wang and Zhang, *Private Private Information in Second-Price Auction*, arXiv:2604.24530v2, Proposition 3.4, p. 15.

A symmetric private private structure with Winner-Dominance and No-Rent Winner
(Proposition 3.4). There is a symmetric private private information structure, with common
signal space an interval `(a, b) ⊆ [0, v̄]` (Section 3.2, p. 16), satisfying Winner-Dominance and
No-Rent Winner (for almost every signal profile).

**Formalization Note.** Definition 3.1's common signal space with uniform marginals is the
Section 3.2 interval `S̄ = (s̲, s̄)`, `s̲, s̄ ∈ [0, max V]`. Section 3's nondegeneracy of `max_i v_i`
(p. 9) is a hypothesis; `N ≥ 2`. -/
theorem proposition_3_4 {N : ℕ} (hN : 2 ≤ N) (P : SymPrior N) (hP : P.MaxNondegenerate) :
    ∃ (a b : ℝ) (I : RealInfo P), 0 ≤ a ∧ b ≤ P.vbar ∧ IsSymPP I.π a b ∧
      WinnerDominance I ∧ NoRentWinner I := by sorry

end PrivPrivSPA

-- Prove2me | Theorems.hex_5f.hex_cd.Thm_PrivPrivSPA_proposition_3_8
-- name    : PrivPrivSPA.proposition_3_8
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T21:24:41.153489+00:00
-- url     : https://prove2.me/theorems/5fcd1b38-1e71-5015-9b18-7799477f6482
-- title:
--   Proposition 3.8 — a structure meeting Lemma 3.7's conditions with Winner-Dominance
-- statement:
--   Assume $\max_iv_i$ is nondegenerate and let $0<\varepsilon\le1$. There is a symmetric private private information structure satisfying the conditions of Lemma 3.7 for $\varepsilon$ such that Winner-Dominance holds at almost every signal profile with a unique highest signal.
--
--   Differences from the source:
--   - encoding: N bidders → bidders Fin N with hypothesis 2 ≤ N; reason: secmax of a single bid is undefined; the proofs work with N ≥ 2 ("for N ≥ 2", p. 47)
--   - reading: common discrete value space V ⊆ [0,1], v̄ = max V, prior λ ∈ Δ(V^N), symmetric → V countable (finite or countably infinite) with greatest element vbar, λ a PMF on Fin N → ℝ supported in V^N and invariant under permutations of coordinates (SymPrior); reason: "discrete" is read as countable; restricting to finite V would be a special case
--   - reading: Section 3 standing assumption, stated once (p. 9): max_i v_i nondegenerate → hypothesis hP : P.MaxNondegenerate (max v not constant on supp λ); reason: the section restricts to this case and footnote 11 says exact extraction fails otherwise
--   - reading: posterior conditions for every signal profile s → for almost every signal profile (with respect to the signal law), via the conditional kernel postOf; reason: posteriors (regular conditional laws) are defined only up to null sets of signal profiles
--   - reading: common signal space with uniform marginals (Definition 3.1) → real signals, uniform on a common interval (a, b) with 0 ≤ a < b ≤ vbar (IsSymPP); reason: Section 3.2 (p. 16) fixes the signal space S̄ = (s̲, s̄), s̲, s̄ ∈ [0, max V]; "uniform" needs such a reference set
--   - reading: "satisfying the conditions of Lemma 3.7" (ε not named) → for every ε ∈ (0, 1], a structure satisfying Lemma37Conditions for that ε; reason: the proof fixes ε first (pp. 48–51) with Lemma 3.7's range ε ∈ (0, 1]
-- source:
--   Liu, Tang, Wang and Zhang, Private Private Information in Second-Price Auction, arXiv:2604.24530v2, Proposition 3.8, p. 21

import Mathlib
import Definitions.hex_06.hex_50.Def_PrivPrivSPA_Conditions

open MeasureTheory ProbabilityTheory

namespace PrivPrivSPA

/-- Liu, Tang, Wang and Zhang, *Private Private Information in Second-Price Auction*, arXiv:2604.24530v2, Proposition 3.8, p. 21.

A structure meeting Lemma 3.7's conditions with Winner-Dominance (Proposition 3.8). For
every `ε ∈ (0, 1]` there is a symmetric private private information structure satisfying the
conditions of Lemma 3.7 for `ε` (common interval `(a, b) ⊆ [0, v̄]` of length at most `ε`, (2a),
(2b)) such that Winner-Dominance holds at almost every profile with a unique highest signal.

**Formalization Note.** The proposition does not name `ε`; it is the `ε` of Lemma 3.7, fixed
first in the proof (pp. 48–51), with Lemma 3.7's range `(0, 1]`. Section 3's nondegeneracy of
`max_i v_i` is a hypothesis; `N ≥ 2`. -/
theorem proposition_3_8 {N : ℕ} (hN : 2 ≤ N) (P : SymPrior N) (hP : P.MaxNondegenerate)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ (a b : ℝ) (I : RealInfo P),
      Lemma37Conditions I a b ε ∧ WinnerDominanceUniqueTop I := by sorry

end PrivPrivSPA

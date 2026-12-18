-- Prove2me | Theorems.hex_d0.hex_2b.Thm_PropRankAgg_claim_B_2
-- name    : PropRankAgg.claim_B_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:52:29.479691+00:00
-- url     : https://prove2.me/theorems/d02b8439-2c5b-5bc7-9921-1574b8f7b9f0
-- title:
--   Claim (2) in the proof of Proposition 3.1 — for $m \in \{5,6\}$, $\Delta \le \frac12\binom{m-1}2$ implies $d > 2m/3$
-- statement:
--   Let $m \ge 5$, let $\succ_3, \succ_4$ be admissible for the construction of Appendix B, let $R$ be its profile and let $\rhd_{\mathrm{SqK}}$ be any Squared Kemeny ranking for $R$; $\rhd^* = x_m, \dots, x_1$. If $m \in \{5, 6\}$ and $\Delta(\rhd_{\mathrm{SqK}}, \rhd^*) \le \frac12\binom{m-1}2$, then the rank $d$ of $x_1$ in $\rhd_{\mathrm{SqK}}$ satisfies $d > \frac{2m}{3}$.
--
--   Differences from the source:
--   - encoding: candidates C = {x1, …, xm}; rankings are strict linear orders, ℛ the set of all m! of them → candidates Fin m; a ranking is the published ManipPotential.Ranking m = Equiv.Perm (Fin m), read as a position map (r x = 0-based position of x); reason: each strict linear order on m candidates is exactly one such permutation; same instances
--   - encoding: x1 and 'x1 last' → the candidate of index 0 (conditions written as ∀ x, x.val = 0 → …); last = 0-based position m − 1; reason: x_j is index j − 1 of Fin m
--   - encoding: Appendix B weights R(≻1) = m/5, R(≻2) = R(≻3) = R(≻4) = (C(m,2) − m/5)/3, summing to C(m,2) → the normalized weights (m/5)/C(m,2) and (1/3)(1 − (m/5)/C(m,2)) of the proof sketch (p. 7), so R is a profile; reason: Appendix B notes that scaling all weights by 1/C(m,2) does not change the Squared Kemeny minimizers; Δ and d do not depend on R
--   - generalization: ▷_SqK, the ranking returned by the Squared Kemeny rule (tie-breaking unspecified) → every minimizer ▷ of ∑_≻ R(≻) swap(≻, ▷)²; reason: the paper says the tie-breaking does not matter; the tie-broken output is one of the minimizers, so the Lean statement specializes to the source claim
-- source:
--   Patrick Lederer, Proportional Representation in Rank Aggregation, arXiv:2508.16177v2, Claim (2) in the proof of Proposition 3.1, Appendix B, p. 27 (PDF 28)

import Mathlib
import Definitions.hex_69.hex_67.Def_PropRankAgg_SquaredKemeny
import Definitions.hex_92.hex_f5.Def_PropRankAgg_AppendixB

open ManipPotential

namespace PropRankAgg

/-- **Claim (2) in the proof of Proposition 3.1** (arXiv:2508.16177v2, Appendix B, p. 27, PDF 28).
In the setting of Appendix B (admissible `≻₃, ≻₄`, any Squared Kemeny ranking `▷_SqK` for the profile
`R`): if `m ∈ {5, 6}` and `Δ(▷_SqK, ▷*) ≤ ½ · C(m-1, 2)`, then the rank `d` of `x₁` in `▷_SqK`
satisfies `d > 2m/3`. -/
theorem claim_B_2 (m : ℕ) (hm : m = 5 ∨ m = 6) (r3 r4 : Ranking m) (h3 : AppBIsR3 r3)
    (h4 : AppBIsR4 r3 r4) (o : Ranking m) (ho : IsSqKOutput (appBProfile r3 r4) o)
    (hΔ : (appB_delta o (appB_rstar m) : ℝ) ≤ ((m - 1).choose 2 : ℝ) / 2) :
    2 * (m : ℝ) / 3 < (appB_d o : ℝ) := by sorry

end PropRankAgg

-- Prove2me | Theorems.hex_7b.hex_3a.Thm_PropRankAgg_claim_B_5
-- name    : PropRankAgg.claim_B_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:52:30.143742+00:00
-- url     : https://prove2.me/theorems/7b3af192-b070-5272-bf59-614f9f4a6d23
-- title:
--   Claim (5) in the proof of Proposition 3.1 — for $m \ge 7$, $d > 2m/3 + 1$ implies $\Delta(\rhd_{\mathrm{SqK}}, \rhd^*) = 0$
-- statement:
--   Let $m \ge 5$, let $\succ_3, \succ_4$ be admissible for the construction of Appendix B, let $R$ be its profile and let $\rhd_{\mathrm{SqK}}$ be any Squared Kemeny ranking for $R$; $\rhd^* = x_m, \dots, x_1$. If $m \ge 7$ and $d > \frac{2m}{3} + 1$, then $\Delta(\rhd_{\mathrm{SqK}}, \rhd^*) = 0$.
--
--   Differences from the source:
--   - encoding: candidates C = {x1, …, xm}; rankings are strict linear orders, ℛ the set of all m! of them → candidates Fin m; a ranking is the published ManipPotential.Ranking m = Equiv.Perm (Fin m), read as a position map (r x = 0-based position of x); reason: each strict linear order on m candidates is exactly one such permutation; same instances
--   - encoding: x1 and 'x1 last' → the candidate of index 0 (conditions written as ∀ x, x.val = 0 → …); last = 0-based position m − 1; reason: x_j is index j − 1 of Fin m
--   - encoding: Appendix B weights R(≻1) = m/5, R(≻2) = R(≻3) = R(≻4) = (C(m,2) − m/5)/3, summing to C(m,2) → the normalized weights (m/5)/C(m,2) and (1/3)(1 − (m/5)/C(m,2)) of the proof sketch (p. 7), so R is a profile; reason: Appendix B notes that scaling all weights by 1/C(m,2) does not change the Squared Kemeny minimizers; Δ and d do not depend on R
--   - generalization: ▷_SqK, the ranking returned by the Squared Kemeny rule (tie-breaking unspecified) → every minimizer ▷ of ∑_≻ R(≻) swap(≻, ▷)²; reason: the paper says the tie-breaking does not matter; the tie-broken output is one of the minimizers, so the Lean statement specializes to the source claim
--   - reading: 'If If m ≥ 7 and d > 2m/3 + 1, then …' (doubled word) → a single implication with hypotheses m ≥ 7 and d > 2m/3 + 1; reason: the doubled 'If' is a typesetting slip; nothing else is affected
-- source:
--   Patrick Lederer, Proportional Representation in Rank Aggregation, arXiv:2508.16177v2, Claim (5) in the proof of Proposition 3.1, Appendix B, p. 27 (PDF 28)

import Mathlib
import Definitions.hex_69.hex_67.Def_PropRankAgg_SquaredKemeny
import Definitions.hex_92.hex_f5.Def_PropRankAgg_AppendixB

open ManipPotential

namespace PropRankAgg

/-- **Claim (5) in the proof of Proposition 3.1** (arXiv:2508.16177v2, Appendix B, p. 27, PDF 28;
printed "If If", a doubled word). In the setting of Appendix B (admissible `≻₃, ≻₄`, any Squared
Kemeny ranking `▷_SqK` for the profile `R`): if `m ≥ 7` and `d > 2m/3 + 1`, then
`Δ(▷_SqK, ▷*) = 0`. -/
theorem claim_B_5 (m : ℕ) (hm : 7 ≤ m) (r3 r4 : Ranking m) (h3 : AppBIsR3 r3)
    (h4 : AppBIsR4 r3 r4) (o : Ranking m) (ho : IsSqKOutput (appBProfile r3 r4) o)
    (hd : 2 * (m : ℝ) / 3 + 1 < (appB_d o : ℝ)) :
    appB_delta o (appB_rstar m) = 0 := by sorry

end PropRankAgg

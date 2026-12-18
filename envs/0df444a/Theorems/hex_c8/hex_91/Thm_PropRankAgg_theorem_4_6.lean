-- Prove2me | Theorems.hex_c8.hex_91.Thm_PropRankAgg_theorem_4_6
-- name    : PropRankAgg.theorem_4_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:51:58.153815+00:00
-- url     : https://prove2.me/theorems/c8911566-0f1f-5879-8378-6d801ebf1866
-- title:
--   Theorem 4.6 — PSB guarantees every subprofile $S$ average utility $\ge \binom m2 |S|/4 - 3/16$
-- statement:
--   Let $R$ be a profile on $m$ candidates and $\rhd$ a ranking chosen by PSB (any tie-breaking). For every subprofile $S$ of $R$, $\frac{1}{|S|}\sum_{\succ} S(\succ) u(\succ, \rhd) \ge \binom m2 \frac{|S|}4 - \frac3{16}$, stated as $\sum_{\succ} S(\succ) u(\succ, \rhd) \ge |S|\left(\binom m2 \frac{|S|}4 - \frac3{16}\right)$.
--
--   Differences from the source:
--   - encoding: candidates C = {x1, …, xm}; rankings are strict linear orders, ℛ the set of all m! of them → candidates Fin m; a ranking is the published ManipPotential.Ranking m = Equiv.Perm (Fin m), read as a position map (r x = 0-based position of x); reason: each strict linear order on m candidates is exactly one such permutation; same instances
--   - encoding: 1-based rounds i with X_i = {x_i, …, x_m} and x_i the i-th candidate → 0-based k = i − 1, X_i = laterCands o k, x_i = o.symm ⟨k, _⟩; reason: index shift only
--   - generalization: PSB(R) is one ranking chosen with a fixed tie-breaking order → every ranking PSB can output on R under some tie-breaking (a relation); reason: the paper states that all results also hold for the set-valued view (§2, p. 4); the output for any fixed tie-breaking order is one of these, so the Lean statement specializes to the source claim
--   - encoding: PSB payment (m − i) u(≻, x*, X_i) b_i(≻) / U(b_i, x*, X_i), undefined when U = 0 → Lean division with t / 0 = 0 (payment 0); reason: U = 0 only in round m, where the proof sets π(≻, x_m) = 0, or in a zero-budget state; the rule is unchanged wherever the printed formula is defined
--   - generalization: (1/|S|) ∑_≻ S(≻) u(≻, ▷) ≥ C(m,2)·|S|/4 − 3/16 for every subprofile S → |S| · (C(m,2)·|S|/4 − 3/16) ≤ ∑_≻ S(≻) u(≻, ▷) for every subprofile S; reason: equivalent for |S| > 0 (multiply by |S|); at |S| = 0 the printed left side is undefined and the Lean inequality reads 0 ≤ 0, so it specializes to the source claim
-- source:
--   Patrick Lederer, Proportional Representation in Rank Aggregation, arXiv:2508.16177v2, Theorem 4.6, p. 12 (PDF 13)

import Mathlib
import Definitions.hex_cf.hex_ad.Def_PropRankAgg_Profile
import Definitions.hex_a5.hex_4e.Def_PropRankAgg_PSB

open ManipPotential

namespace PropRankAgg

/-- **Theorem 4.6** (arXiv:2508.16177v2, p. 12, PDF 13). Let `R` be a profile on `m` candidates and
`▷` a ranking chosen by the Proportional Sequential Borda rule (any tie-breaking). For every
subprofile `S` of `R`,
`(1/|S|) ∑_{≻ ∈ ℛ} S(≻) u(≻, ▷) ≥ C(m,2) · |S|/4 - 3/16`.

**Formalization Note** Stated multiplied by `|S|`:
`∑_{≻} S(≻) u(≻, ▷) ≥ |S| · (C(m,2) · |S|/4 - 3/16)`. For `|S| > 0` this is the printed inequality;
at `|S| = 0`, where `1/|S|` is undefined, both sides are `0`. -/
theorem theorem_4_6 {m : ℕ} (R : Ranking m → ℝ) (hR : IsProfile R) (o : Ranking m)
    (ho : IsPSBOutput R o) (S : Ranking m → ℝ) (hS : IsSubprofile R S) :
    size S * ((m.choose 2 : ℝ) * size S / 4 - 3 / 16) ≤ ∑ p, S p * (util p o : ℝ) := by sorry

end PropRankAgg

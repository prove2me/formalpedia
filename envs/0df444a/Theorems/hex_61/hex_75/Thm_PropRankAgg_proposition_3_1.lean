-- Prove2me | Theorems.hex_61.hex_75.Thm_PropRankAgg_proposition_3_1
-- name    : PropRankAgg.proposition_3_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:52:37.073569+00:00
-- url     : https://prove2.me/theorems/6175d005-5d06-5120-bfbc-4e498c8ae914
-- title:
--   Proposition 3.1 — Squared Kemeny fails uJR: a ranking of weight $(m/5)/\binom m2$ gets utility $0$
-- statement:
--   For all $m \ge 5$ there are a profile $R$ and a ranking $\succ$ with $R(\succ) = \frac{m}{5}/\binom m2$ and $u(\succ, \rhd) = 0$ for every Squared Kemeny ranking $\rhd$ of $R$.
--
--   Differences from the source:
--   - encoding: candidates C = {x1, …, xm}; rankings are strict linear orders, ℛ the set of all m! of them → candidates Fin m; a ranking is the published ManipPotential.Ranking m = Equiv.Perm (Fin m), read as a position map (r x = 0-based position of x); reason: each strict linear order on m candidates is exactly one such permutation; same instances
--   - generalization: ▷_SqK, the ranking returned by the Squared Kemeny rule (tie-breaking unspecified) → every minimizer ▷ of ∑_≻ R(≻) swap(≻, ▷)²; reason: the paper says the tie-breaking does not matter; the tie-broken output is one of the minimizers, so the Lean statement specializes to the source claim
-- source:
--   Patrick Lederer, Proportional Representation in Rank Aggregation, arXiv:2508.16177v2, Proposition 3.1, p. 6 (PDF 7)

import Mathlib
import Definitions.hex_cf.hex_ad.Def_PropRankAgg_Profile
import Definitions.hex_69.hex_67.Def_PropRankAgg_SquaredKemeny

open ManipPotential

namespace PropRankAgg

/-- **Proposition 3.1** (arXiv:2508.16177v2, p. 6, PDF 7). For all `m ≥ 5` there is a profile `R`
and a ranking `≻` with `R(≻) = (m/5)/C(m,2)` and `u(≻, SqK(R)) = 0`.

**Formalization Note** `u(≻, ▷) = 0` is asserted for *every* Squared Kemeny minimizer `▷` of `R`,
so the statement holds for every tie-breaking of the rule. -/
theorem proposition_3_1 (m : ℕ) (hm : 5 ≤ m) :
    ∃ (R : Ranking m → ℝ) (p : Ranking m), IsProfile R ∧
      R p = ((m : ℝ) / 5) / (m.choose 2 : ℝ) ∧
      ∀ o : Ranking m, IsSqKOutput R o → util p o = 0 := by sorry

end PropRankAgg

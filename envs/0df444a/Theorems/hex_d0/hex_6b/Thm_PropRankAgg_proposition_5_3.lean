-- Prove2me | Theorems.hex_d0.hex_6b.Thm_PropRankAgg_proposition_5_3
-- name    : PropRankAgg.proposition_5_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:52:57.498652+00:00
-- url     : https://prove2.me/theorems/d06b88f9-4647-5819-9d3a-05993f267c94
-- title:
--   Proposition 5.3 — pair-priceability implies sPJR
-- statement:
--   If a ranking $\rhd$ is pair-priceable for a profile $R$, then $\rhd$ satisfies sPJR for $R$.
--
--   Differences from the source:
--   - encoding: candidates C = {x1, …, xm}; rankings are strict linear orders, ℛ the set of all m! of them → candidates Fin m; a ranking is the published ManipPotential.Ranking m = Equiv.Perm (Fin m), read as a position map (r x = 0-based position of x); reason: each strict linear order on m candidates is exactly one such permutation; same instances
--   - encoding: π : ℛ × A(▷) → [0, 1] → π : Ranking m → Fin m × Fin m → ℝ, with the range [0, 1] and conditions (1)–(4) imposed only on pairs in A(▷) = pairSet o; reason: values off A(▷) enter no condition, so the restriction of π to ℛ × A(▷) is exactly the paper's payment function
-- source:
--   Patrick Lederer, Proportional Representation in Rank Aggregation, arXiv:2508.16177v2, Proposition 5.3, p. 15 (PDF 16)

import Mathlib
import Definitions.hex_61.hex_d6.Def_PropRankAgg_SPJR
import Definitions.hex_a5.hex_d0.Def_PropRankAgg_PairPriceable

open ManipPotential

namespace PropRankAgg

/-- **Proposition 5.3** (arXiv:2508.16177v2, p. 15, PDF 16). If a ranking is pair-priceable for a
profile, it also satisfies sPJR for that profile. -/
theorem proposition_5_3 {m : ℕ} (R : Ranking m → ℝ) (hR : IsProfile R) (o : Ranking m)
    (ho : PairPriceable R o) : SPJR R o := by sorry

end PropRankAgg

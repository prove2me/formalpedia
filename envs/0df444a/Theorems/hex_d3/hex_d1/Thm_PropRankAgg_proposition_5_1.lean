-- Prove2me | Theorems.hex_d3.hex_d1.Thm_PropRankAgg_proposition_5_1
-- name    : PropRankAgg.proposition_5_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:53:02.207615+00:00
-- url     : https://prove2.me/theorems/d3d1aa6b-3a21-5095-ac95-a96ba6a36f81
-- title:
--   Proposition 5.1 — PSB fails sPJR
-- statement:
--   There are a number $m$ of candidates and a profile $R$ such that $R$ has a PSB output and every ranking PSB can output on $R$ (any tie-breaking) fails sPJR for $R$. (The paper's witness: $m = 26$, eight rankings with weights $\frac{293}{4}\cdot\frac1{325}$ and $\frac{32}{4}\cdot\frac1{325}$.)
--
--   Differences from the source:
--   - encoding: candidates C = {x1, …, xm}; rankings are strict linear orders, ℛ the set of all m! of them → candidates Fin m; a ranking is the published ManipPotential.Ranking m = Equiv.Perm (Fin m), read as a position map (r x = 0-based position of x); reason: each strict linear order on m candidates is exactly one such permutation; same instances
--   - generalization: PSB(R), the output under a fixed tie-breaking order, fails sPJR for some profile R → some profile R has a PSB output, and every ranking PSB can output on R (any tie-breaking) fails sPJR; reason: the paper checks every reordering of x1, …, x4 (the only ties); the fixed-tie-break output is one of these outputs, and the existence conjunct only excludes a vacuous witness
--   - encoding: PSB payment (m − i) u(≻, x*, X_i) b_i(≻) / U(b_i, x*, X_i), undefined when U = 0 → Lean division with t / 0 = 0 (payment 0); reason: U = 0 only in round m, where the proof sets π(≻, x_m) = 0, or in a zero-budget state; the rule is unchanged wherever the printed formula is defined
-- source:
--   Patrick Lederer, Proportional Representation in Rank Aggregation, arXiv:2508.16177v2, Proposition 5.1, p. 14 (PDF 15)

import Mathlib
import Definitions.hex_61.hex_d6.Def_PropRankAgg_SPJR
import Definitions.hex_a5.hex_4e.Def_PropRankAgg_PSB

open ManipPotential

namespace PropRankAgg

/-- **Proposition 5.1** (arXiv:2508.16177v2, p. 14, PDF 15). PSB fails sPJR: there are a number `m`
of candidates and a profile `R` such that `R` has a PSB output and every ranking PSB can output on
`R` (any tie-breaking) fails sPJR for `R`.

**Formalization Note** The paper's witness has `m = 26` candidates and eight rankings with weights
`(293/4)/325` and `(32/4)/325`; the statement is the existential one. The conjunct "`R` has a PSB
output" excludes a vacuous witness; every profile has one. -/
theorem proposition_5_1 :
    ∃ (m : ℕ) (R : Ranking m → ℝ), IsProfile R ∧ (∃ o, IsPSBOutput R o) ∧
      ∀ o : Ranking m, IsPSBOutput R o → ¬ SPJR R o := by sorry

end PropRankAgg

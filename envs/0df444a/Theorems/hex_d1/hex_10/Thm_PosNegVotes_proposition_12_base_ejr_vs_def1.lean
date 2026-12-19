-- Prove2me | Theorems.hex_d1.hex_10.Thm_PosNegVotes_proposition_12_base_ejr_vs_def1
-- name    : PosNegVotes.proposition_12_base_ejr_vs_def1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T17:32:46.863884+00:00
-- url     : https://prove2.me/theorems/d11083b9-d11b-5498-96f0-7bc6d7aa3492
-- title:
--   Proposition 12 — Base-EJR claims exceed the Definition 1 claim by less than $|S|/(n-|S|)$ (corrected: $\emptyset \ne S \ne V$)
-- statement:
--   Consider an election $E$ and a group $S$ with $\emptyset \ne S \ne V$ that is $\ell$-cohesive (Definition 6) for a positive integer $\ell$. For each $k$-element subset $W \subseteq C$ there is a voter $i \in S$ with $u_i(W) \ge \ell$, or
--   $$\ell < \frac{|S|}{n}\big(|D_S| + \min(k, |A_S|)\big) + \frac{|S|}{n - |S|}.$$
--
--   Differences from the source:
--   - correction: any ℓ-cohesive group S → S ≠ ∅ and S ≠ V; reason: at S = V the term |S|/(n − |S|) is undefined, and read as 0 the claim fails (one voter approving one of two candidates, k = ℓ = 1, W the other candidate); S = ∅ has no voter i ∈ S while ∅ is ℓ-cohesive for ℓ ≤ m; with ∅ ≠ S ≠ V the claim held on 6,000 random instances
--   - correction: Definition 6: X ⊆ A_S and ℓ/|T|+ℓ → X ⊆ A_S ∪ ¬D_S and ℓ/(|T| + ℓ); reason: notation repair, as in Proposition 10
--   - encoding: u_i(W) for a k-element W ⊆ C → u_i evaluated on the complete outcome P(W); reason: the paper’s utility of a committee in the symmetric model (PDF pp. 6–7)
-- source:
--   Kraiczy, Papasotiropoulos, Pierczyński, Skowron, Proportional Committee Elections with Positive and Negative Votes, arXiv:2503.01985v2, Proposition 12, PDF p. 34

import Mathlib
import Definitions.hex_66.hex_2f.Def_PosNegVotes_BaseEJR
import Definitions.hex_04.hex_03.Def_PosNegVotes_SymmetricUtility

namespace PosNegVotes

/-- **Proposition 12** (arXiv:2503.01985v2, PDF p. 34): consider an election `E` and fix any
`ℓ`-cohesive (Definition 6) group of voters `S`. For each `k`-element subset `W ⊆ C` there exists
a voter `i ∈ S` such that `u_i(W) ⩾ ℓ`, or `ℓ < |S|/n · (|D_S| + min(k, |A_S|)) + |S|/(n − |S|)`.

**Formalization Note** `u_i(W)` is evaluated on the complete outcome `P(W)`. `S ≠ ∅` and `S ≠ V`
are boundary corrections: for `S = V` the term `|S|/(n − |S|)` is undefined and the claim fails
with it read as `0` (one voter approving one of two candidates, `k = 1`, `ℓ = 1`, `W` the other
candidate); for `S = ∅` there is no voter `i ∈ S`. -/
theorem proposition_12_base_ejr_vs_def1 {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V]
    [DecidableEq C] (E : Election V C) (S : Finset V) (ℓ : ℕ) (hS : S.Nonempty)
    (hSV : S ≠ Finset.univ) (hℓ : 0 < ℓ) (hcoh : E.IsBaseCohesive S ℓ)
    (W : Finset C) (hW : W.card = E.k) :
    (∃ i ∈ S, ℓ ≤ E.utility i W) ∨
      (ℓ : ℝ) < (S.card : ℝ) / (Fintype.card V : ℝ) *
          (((E.commonDisapproved S).card : ℝ) + ((min E.k (E.commonApproved S).card : ℕ) : ℝ)) +
        (S.card : ℝ) / ((Fintype.card V : ℝ) - S.card) := by sorry

end PosNegVotes

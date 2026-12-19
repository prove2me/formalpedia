-- Prove2me | Theorems.hex_52.hex_a4.Thm_PosNegVotes_lemma_3_swap_estimate
-- name    : PosNegVotes.lemma_3_swap_estimate
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T17:34:52.643886+00:00
-- url     : https://prove2.me/theorems/52a41459-fd53-5d7f-8960-3a5afc0b5484
-- title:
--   Lemma 3 — $\Delta_{N\setminus S} > -(k'+1)(n-|S|)$ (corrected: $\emptyset \ne S \ne N$)
-- statement:
--   In the construction of the proof of Theorem 2, let $S$ be a group of voters with $\emptyset \ne S \ne N$, $W$ a committee with $|W^+| = k$ (complete outcome), $A^+ \subseteq A_S$ with $|A^+| = d^+ = \min(k, |A_S|)$, $a = |A^+ \cap W^+| < k$, $k' = k - a$, any labellings $a_0, \dots, a_{d^+-a-1}$ of $A^+ \setminus W^+$ and $b_0, \dots, b_{k'-1}$ of $W^+ \setminus A^+$, and assume (PDF p. 10) that every voter $i \in N \setminus S$ who approves some $\neg c \in W^-$ has $c \in A^+$ or $c \in D_S$. Then
--   $$\Delta_{N\setminus S} > -(k'+1)(n - |S|).$$
--
--   Differences from the source:
--   - correction: any group S ⊆ N → S ≠ ∅ and S ≠ N; reason: for S = N both sides are 0 and the strict inequality fails; for S = ∅ (A_∅ = D_∅ = C) the bound fails: one voter with A = {c2}, D = {c1}, m = 6, k = 3, W = {c0, c3, c4}, A⁺ = {c1, c2, c4} gives Δ = −4 < −3 for every labelling; with ∅ ≠ S ≠ N the bound held strictly on 200,000 random instances
--   - correction: swap rule (2): ¬x ∈ (D_S ∖ W) ∖ T → ¬x ∈ (¬D_S ∖ P(W)) ∖ T(φ_j), i.e. x ∈ D_S ∩ W⁺ with ¬x ∉ T(φ_j); reason: notation repair: T ⊆ ¬D_S and the added item ¬x is negative (Figure 1, PDF p. 10, swaps (¬c1, c1), (¬c2, c2))
--   - encoding: |W⁺| = k after padding W⁺ with dummy candidates; complete W → hypothesis W.card = k; committees stand for complete outcomes P(W); reason: the lemma is stated after the WLOG steps of PDF p. 9; the padding is not performed inside the statement
--   - encoding: labellings a_0, …, a_{d⁺−a−1} and b_0, …, b_{k′−1} → functions al, bl : ℕ → C whose first d⁺ − a (resp. k′) values enumerate A⁺ ∖ W⁺ (resp. W⁺ ∖ A⁺); reason: same labellings; the statement holds for every labelling
-- source:
--   Kraiczy, Papasotiropoulos, Pierczyński, Skowron, Proportional Committee Elections with Positive and Negative Votes, arXiv:2503.01985v2, Lemma 3, PDF p. 11 (proof Appendix A.1, PDF pp. 21–24)

import Mathlib
import Definitions.hex_52.hex_12.Def_PosNegVotes_Theorem2Construction

namespace PosNegVotes

/-- **Lemma 3** (arXiv:2503.01985v2, PDF p. 11; proof in Appendix A.1, PDF pp. 21–24): in the
construction of the proof of Theorem 2, `Δ_{N∖S} > −(k' + 1)(n − |S|)`.

Setting (PDF pp. 8–10): `S` a group of voters, `W` a committee with `|W⁺| = k` (complete outcome
`P(W)`), `A⁺ ⊆ A_S` with `|A⁺| = d⁺ = min(k, |A_S|)`, `a = |A⁺ ∩ W⁺| < k`, `k' = k − a`, the
candidates of `A⁺ ∖ W⁺` labelled `al 0, …, al (d⁺ − a − 1)` and those of `W⁺ ∖ A⁺` labelled
`bl 0, …, bl (k' − 1)`, and the standing assumption of PDF p. 10: every voter `i ∈ N ∖ S` who
approves some `¬c ∈ W⁻` (i.e. `c ∈ D_i`, `c ∉ W`) has `c ∈ A⁺` or `c ∈ D_S`.

**Formalization Note** `S ≠ ∅` and `S ≠ N` are boundary corrections: for `S = N` both sides are
`0` and the strict inequality fails; for `S = ∅` the construction breaks down (`A_∅ = D_∅ = C`
overlap) and the bound fails (e.g. one voter, `m = 6`, `k = 3`). -/
theorem lemma_3_swap_estimate {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V]
    [DecidableEq C] (E : Election V C) (S : Finset V) (W Aplus : Finset C) (al bl : ℕ → C)
    (hS : S.Nonempty) (hSV : S ≠ Finset.univ)
    (hW : W.card = E.k)
    (hAplus : Aplus ⊆ E.commonApproved S)
    (hAplus_card : Aplus.card = min E.k (E.commonApproved S).card)
    (ha : (Aplus ∩ W).card < E.k)
    (hal : (Finset.range (Aplus.card - (Aplus ∩ W).card)).image al = Aplus \ W)
    (hbl : (Finset.range (E.k - (Aplus ∩ W).card)).image bl = W \ Aplus)
    (hwlog : ∀ i ∉ S, ∀ c, c ∉ W → c ∈ E.D i → c ∈ Aplus ∨ c ∈ E.commonDisapproved S) :
    -(((E.k - (Aplus ∩ W).card : ℕ) : ℝ) + 1) * ((Fintype.card V : ℝ) - S.card) <
      E.swapLoss S W Aplus al bl := by sorry

end PosNegVotes

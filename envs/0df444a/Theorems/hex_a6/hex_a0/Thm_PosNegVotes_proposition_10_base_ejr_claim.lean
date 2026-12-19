-- Prove2me | Theorems.hex_a6.hex_a0.Thm_PosNegVotes_proposition_10_base_ejr_claim
-- name    : PosNegVotes.proposition_10_base_ejr_claim
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T17:30:35.464303+00:00
-- url     : https://prove2.me/theorems/a6a0af6b-0afd-5c85-9a48-2100cf5998d6
-- title:
--   Proposition 10 — every positive integer $\ell \le \mathrm{claim}(S)$ is Base-EJR cohesive, tight up to $|S|/(n-|S|)$ (corrected: $S \ne V$; tightness for $S \ne \emptyset$)
-- statement:
--   Consider an election $E$ and a group $S \ne V$. (Sufficiency) For every positive integer $\ell \le \mathrm{claim}(S)$, $S$ is $\ell$-cohesive in the sense of Definition 6. (Tightness) If moreover $S \ne \emptyset$, then for every positive integer $\ell \ge \mathrm{claim}(S) + \frac{|S|}{n - |S|}$, $S$ is not $\ell$-cohesive.
--
--   Differences from the source:
--   - reading: “All the bounds are tight up to an additive term of |S|/(n−|S|)” → no positive integer ℓ ≥ claim(S) + |S|/(n − |S|) is ℓ-cohesive; reason: Relation (6), PDF p. 28: the actual claim exceeds claim(S) by less than |S|/(n − |S|) (strict), which Proposition 12 also uses as a strict bound
--   - correction: Definition 6: X ⊆ A_S and |S|/n > ℓ/|T|+ℓ → X ⊆ A_S ∪ ¬D_S and |S|/n > ℓ/(|T| + ℓ); reason: notation repair: the proof of Proposition 10 proposes X ⊆ A_S ∪ ¬D_S (PDF p. 28) and uses the fraction ℓ/(|T| + ℓ) (Formula (5))
--   - correction: any group S ⊆ V → S ≠ V for both clauses, and S ≠ ∅ for the tightness clause only; reason: claim(S) and |S|/(n − |S|) divide by n − |S| = 0 at S = V (the printed formula is undefined there); at S = ∅ (A_∅ = D_∅ = C) tightness fails: m = 1, n = 2, k = 1 give claim(∅) = 0 while ∅ is 1-cohesive; sufficiency holds at S = ∅ (complete any feasible T to a full outcome) and is kept there; with ∅ ≠ S ≠ V both clauses held on 6,000 random instances (drafting) and on all 6,930 parameter tuples with n ≤ 6, m ≤ 6 (moderation)
-- source:
--   Kraiczy, Papasotiropoulos, Pierczyński, Skowron, Proportional Committee Elections with Positive and Negative Votes, arXiv:2503.01985v2, Proposition 10, PDF pp. 27–28 (proof PDF pp. 28–34)

import Mathlib
import Definitions.hex_66.hex_2f.Def_PosNegVotes_BaseEJR

namespace PosNegVotes

/-- **Proposition 10** (arXiv:2503.01985v2, PDF pp. 27–28; proof PDF pp. 28–34): consider an
election `E`. A set of voters `S ⊆ V` is `ℓ`-cohesive (Definition 6, Base EJR) if
`ℓ ⩽ claim(S)` (the five-case bound `baseClaim`). All the bounds are tight up to an additive term
of `|S|/(n − |S|)`.

**Formalization Note** Two clauses: (sufficiency) every positive integer `ℓ ⩽ claim(S)` is
cohesive; (tightness, read with Relation (6), PDF p. 28: the actual claim exceeds `claim(S)` by
less than `|S|/(n − |S|)`) no positive integer `ℓ ⩾ claim(S) + |S|/(n − |S|)` is cohesive.
`S ≠ V` excludes the group for which the printed `claim(S)` and `|S|/(n − |S|)` divide by zero.
The tightness clause also needs `S ≠ ∅` (a boundary correction): with `A_∅ = D_∅ = C` (empty
intersections) it fails for `S = ∅` (`m = 1`, `n = 2`, `k = 1`: `claim(∅) = 0`, yet `∅` is
`1`-cohesive). Sufficiency holds for `S = ∅` and is stated without that hypothesis. -/
theorem proposition_10_base_ejr_claim {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V]
    [DecidableEq C] (E : Election V C) (S : Finset V) (hSV : S ≠ Finset.univ) :
    (∀ ℓ : ℕ, 0 < ℓ → (ℓ : ℝ) ≤ E.baseClaim S → E.IsBaseCohesive S ℓ) ∧
      (S.Nonempty → ∀ ℓ : ℕ, 0 < ℓ →
        E.baseClaim S + (S.card : ℝ) / ((Fintype.card V : ℝ) - S.card) ≤ ℓ →
          ¬ E.IsBaseCohesive S ℓ) := by sorry

end PosNegVotes

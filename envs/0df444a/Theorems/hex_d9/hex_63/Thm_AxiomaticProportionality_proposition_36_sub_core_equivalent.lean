-- Prove2me | Theorems.hex_d9.hex_63.Thm_AxiomaticProportionality_proposition_36_sub_core_equivalent
-- name    : AxiomaticProportionality.proposition_36_sub_core_equivalent
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:39:06.084244+00:00
-- url     : https://prove2.me/theorems/d963c33e-f589-5eaa-9d87-97cd566e3d57
-- title:
--   Proposition 36 — Definition 15 is an equivalent form of the sub-core
-- statement:
--   A committee $W$ is in the sub-core if and only if, for every $C'\subseteq C\setminus W$, every $\ell\in[k]$ and every $N'\subseteq\{i\in N: A_i\cap C'\ne\emptyset\}$ with $|N'|\ge\ell n/k$, we have $|\bigcup_{i\in N'}(A_i\cap W)|>\ell-|C'|$.
--
--   Differences from the source:
--   - encoding: instances I = (N, A, C, k) with N = [n] (n ∈ ℕ⁺), a finite candidate set C, ballots A_i ⊆ C, k ∈ ℕ⁺ and m ≥ k; restrictions I|C′ for |C′| ≥ k → Instance with voters Fin n (0 < n), candidates a Finset ℕ, A i ⊆ C, 0 < k ≤ |C|; a ProportionalityNotion bundles f(I) ⊆ (C choose k); I.restrict C′ h takes the proof h : k ≤ |C′| as a quantified hypothesis; reason: every finite candidate set is in bijection with a finite set of naturals and every renaming is expressible, so the instance class is the same up to relabelling; the size proof always exists where it is quantified
--   - encoding: rational thresholds |N′| ≥ ℓn/k, |N′| ≥ |T|n/k, |N′| > ℓn/(k+1) → ℓ·n ≤ k·|N′|, |T|·n ≤ k·|N′|, ℓ·n < (k+1)·|N′| in ℕ; reason: k > 0, so cross-multiplication is an equivalence
--   - encoding: |⋃_{i∈N′} A_i ∩ W| > ℓ − |C′| → ℓ < |⋃_{i∈N′} (A_i ∩ W)| + |C′| in ℕ; reason: equivalent in ℤ; avoids truncated subtraction
--   - reading: A_i ∩ C′ ⊃ A_i ∩ W (Definition 30) → strict superset ⊂; reason: the brief and the proof of Proposition 36 use a proper superset; with ⊇ the whole electorate (k-large) would deviate with C′ = ⋃_i (A_i ∩ W) ⊆ W of size at most k, so no committee would be in the sub-core
--   - reading: Proposition 36 states the condition without a quantifier over ℓ → ∀ ℓ ∈ [k] (SubCoreDef15Cond); reason: Proposition 36 proves the equivalence with Definition 15, which quantifies ℓ ∈ [k]
-- source:
--   Dong, Peters, An Axiomatic Analysis of Proportionality Notions in Approval-Based Multiwinner Voting, arXiv:2605.04612v1, Proposition 36, printed p. 41 (PDF p. 42)

import Mathlib
import Definitions.hex_ca.hex_19.Def_AxiomaticProportionality_FullNotions

namespace AxiomaticProportionality

/-- **Proposition 36** (arXiv:2605.04612v1, printed p. 41, PDF p. 42), with the quantifier
`ℓ ∈ [k]` of Definition 15. A committee `W` is in the sub-core if and only if for every
`C' ⊆ C ∖ W`, every `ℓ ∈ [k]` and every `N' ⊆ {i ∈ N : A_i ∩ C' ≠ ∅}` of size at least `ℓ n / k`,
`|⋃_{i ∈ N'} (A_i ∩ W)| > ℓ − |C'|`. -/
theorem proposition_36_sub_core_equivalent (I : Instance) (W : Finset ℕ) (hW : I.IsCommittee W) :
    W ∈ SubCore I ↔ I.SubCoreDef15Cond W := by sorry

end AxiomaticProportionality

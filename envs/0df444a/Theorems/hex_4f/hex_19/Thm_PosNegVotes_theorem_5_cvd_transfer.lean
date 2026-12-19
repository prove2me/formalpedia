-- Prove2me | Theorems.hex_4f.hex_19.Thm_PosNegVotes_theorem_5_cvd_transfer
-- name    : PosNegVotes.theorem_5_cvd_transfer
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T17:32:36.763719+00:00
-- url     : https://prove2.me/theorems/4f192e1c-b660-5e9d-8a2c-53f30d0b77b7
-- title:
--   Theorem 5 — CVD at $T$ transfers any guarantee $g$ from $R(E_T)$ to $E$
-- statement:
--   Let $g : \mathbb N \to \mathbb R$ be nondecreasing with $g(\ell) - g(\ell') \le \ell - \ell'$ for all $\ell' \le \ell$. Suppose the rule $R$ (with $|R(E')| \le k$) guarantees average satisfaction at least $g(\ell)$ to every nonempty $\ell$-cohesive group of every election $E'$. Fix an election $E$ and a set $T \subseteq C$, and let $W = R(E_T)$. If $R$ satisfies CVD at $T$, then $\mathrm{avgsat}_S(W) \ge g(\ell)$ in $E$ for every nonempty $\ell$-cohesive group $S$ of $E$.
--
--   Differences from the source:
--   - generalization: R guarantees g on every election → R guarantees g on every election with the same voter and candidate types as E; reason: a rule on all elections restricts to such a family; the proof uses the guarantee only for E_T
--   - encoding: groups S (avgsat_S divides by |S|) → S nonempty in the hypothesis and in the conclusion; reason: excludes only S = ∅, where the average is undefined
-- source:
--   Kraiczy, Papasotiropoulos, Pierczyński, Skowron, Proportional Committee Elections with Positive and Negative Votes, arXiv:2503.01985v2, Theorem 5, PDF p. 14 (proof Appendix A.2, PDF pp. 24–25)

import Mathlib
import Definitions.hex_04.hex_03.Def_PosNegVotes_SymmetricUtility
import Definitions.hex_67.hex_3a.Def_PosNegVotes_VetoDeletion

namespace PosNegVotes

/-- **Theorem 5** (arXiv:2503.01985v2, PDF p. 14; proof in Appendix A.2, PDF pp. 24–25): let
`g : ℕ → ℝ` be nondecreasing with `g(ℓ) − g(ℓ') ⩽ ℓ − ℓ'` for all `ℓ' ⩽ ℓ` (PDF p. 13). Suppose
that the rule `R` guarantees average satisfaction at least `g(ℓ)` to every `ℓ`-cohesive group.
Fix an election `E` and a set `T ⊆ C`, and let `W = R(E_T)`. If `R` satisfies CVD at `T`, then
for every `ℓ`-cohesive group `S` in `E`, `avgsat_S(W) ⩾ g(ℓ)`.

**Formalization Note** Groups are nonempty (`avgsat` is an average over `S`). The guarantee of
`R` is assumed only on elections with the same voter and candidate types as `E` (the proof uses
it only for `E_T`). -/
theorem theorem_5_cvd_transfer {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V]
    [DecidableEq C] (R : Rule V C) (hR : IsRule R) (g : ℕ → ℝ) (hg_mono : Monotone g)
    (hg_lip : ∀ ℓ ℓ' : ℕ, ℓ' ≤ ℓ → g ℓ - g ℓ' ≤ (ℓ : ℝ) - ℓ')
    (hguar : ∀ (E' : Election V C) (ℓ : ℕ) (S : Finset V), S.Nonempty → E'.IsCohesive S ℓ →
      g ℓ ≤ E'.avgsat S (R E'))
    (E : Election V C) (T : Finset C) (hCVD : SatisfiesCVD R E T)
    (ℓ : ℕ) (S : Finset V) (hS : S.Nonempty) (hcoh : E.IsCohesive S ℓ) :
    g ℓ ≤ E.avgsat S (R (E.restrictVetoes T)) := by sorry

end PosNegVotes

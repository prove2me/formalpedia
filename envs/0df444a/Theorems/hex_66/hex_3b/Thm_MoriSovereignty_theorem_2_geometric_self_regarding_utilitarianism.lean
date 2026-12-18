-- Prove2me | Theorems.hex_66.hex_3b.Thm_MoriSovereignty_theorem_2_geometric_self_regarding_utilitarianism
-- name    : MoriSovereignty.theorem_2_geometric_self_regarding_utilitarianism
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:57:36.441254+00:00
-- url     : https://prove2.me/theorems/663beed9-30e6-5ac4-a86d-4cdf66837ca9
-- title:
--   Theorem 2 — for $n\ge 3$: IOC, unanimity and anonymity $\iff$ geometric self-regarding utilitarianism
-- statement:
--   Suppose $n = |I| \ge 3$ and each $X_i$ has at least two outcomes. Let $\Phi$ assign to every self-regarding utilitarian profile $\succsim_I \in D$ a vNM-rational social preference $\Phi(\succsim_I) \in \mathcal R$. Then $\Phi$ satisfies independence of outside concerns, unanimity and anonymity if and only if $\Phi$ is geometric self-regarding utilitarian: for every $\succsim_I \in D$, every $u_{j,j}$ and $\alpha_{i,j} > 0$ such that each $\succsim_i$ is represented by $\sum_j \alpha_{i,j} u_{j,j}(x_j)$, the preference $\Phi(\succsim_I)$ is represented by $\sum_j \big(\prod_i \alpha_{i,j}\big)^{1/n} u_{j,j}(x_j)$. Both directions are claimed (the paper omits the proof of $\Leftarrow$).
--
--   Differences from the source:
--   - encoding: I a set of n individuals, X = X_1 × ⋯ × X_n, X_{-i} = ∏_{j≠i} X_j, each X_i with at least two outcomes → a Fintype ι, X = ∀ i, X i, X_{-i} = ∀ j : {j // j ≠ i}, X j, [∀ i, Nontrivial (X i)]; reason: the same products and the standing assumption of p. 5
--   - encoding: lotteries Δ(X) (resp. Δ(Y)): probability distributions with finite support; ∫u dP the finite sum (footnote 2) → Lottery Ω: a PMF with finite support; Lottery.expect u P = Σ_{ω ∈ supp P} P(ω) u(ω); marginals are PMF pushforwards; reason: the same objects and the same expected utility
--   - encoding: Φ : D → R → Φ a total map on profiles with Φ(p) vNM-rational for every p ∈ D; IOC, unanimity, anonymity and geometric SRU quantify only over profiles in D; reason: values of Φ outside D enter no statement
--   - encoding: exponent 1/n → Real.rpow with exponent 1/(Fintype.card ι) on the positive base ∏_i α_{i,j}; reason: the real n-th root of a positive number
-- source:
--   Mori, Individual Sovereignty and Other-Regarding Preferences, arXiv:2606.25904v2, Theorem 2, p. 11

import Mathlib
import Definitions.hex_cd.hex_ef.Def_MoriSovereignty_SWF

namespace MoriSovereignty

/-- **Theorem 2** (arXiv:2606.25904v2, Theorem 2, p. 11). Suppose that `n ≥ 3`. Then `Φ` satisfies
independence of outside concerns and is unanimous and anonymous if and only if it is geometric
self-regarding utilitarian.

**Formalization Note** `n = Fintype.card ι` and each `X i` has at least two elements (standing
assumption, p. 5; both are needed, remark on p. 28). `Φ : D → R` is a total map on preference
profiles with `Φ(≿_I) ∈ R` for every `≿_I ∈ D`; the axioms and geometric self-regarding
utilitarianism only constrain `Φ` on `D`. Inputs and outputs of `Φ` are preferences (relations on
finitely supported lotteries), not utility indices. Both directions are stated; the paper omits the
proof of `⇐` (p. 28). -/
theorem theorem_2_geometric_self_regarding_utilitarianism {ι : Type*} [Fintype ι]
    {X : ι → Type*} [∀ i, Nontrivial (X i)] (hn : 3 ≤ Fintype.card ι)
    (Φ : (ι → Pref (∀ j, X j)) → Pref (∀ j, X j))
    (hΦ : ∀ p, IsSRUProfile p → VNMRational (Φ p)) :
    (IndepOutsideConcerns Φ ∧ Unanimous Φ ∧ Anonymous Φ) ↔ GeometricSRU Φ := by sorry

end MoriSovereignty

-- Prove2me | Theorems.hex_ad.hex_ba.Thm_QCapStrongConverse_proposition_14
-- name    : QCapStrongConverse.proposition_14
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:09:16.822356+00:00
-- url     : https://prove2.me/theorems/adba1759-5f47-575b-bb01-ca5b5c586879
-- title:
--   Proposition 14 — finite-block continuity bounds with the explicit moduli $\varepsilon_q(\alpha)$, $\varepsilon_c(\alpha)$, uniform in $n$, and their regularizations
-- statement:
--   Let $\dim B,\dim E\ge2$ (dimensions of the given dilation), $\kappa=\sqrt{\dim B-1}+(\dim B)^{1/4}\sqrt{\dim E-1}$, $s_\alpha=(\alpha-1)/\alpha$,
--   $$\varepsilon_q(\alpha)=2\kappa s_\alpha\log[((\dim B)^2-1)((\dim E)^2-1)]+2h_2(2\kappa s_\alpha),\qquad\varepsilon_c(\alpha)=4\kappa s_\alpha\log((\dim B)^2-1)+2h_2(2\kappa s_\alpha),$$
--   and let $\alpha>1$ satisfy $\alpha\le4\kappa/(4\kappa-1)$. Then, for every $n\ge1$,
--   $$0\le Q^{(1)}_\alpha(\mathcal N^{\otimes n})-Q^{(1)}(\mathcal N^{\otimes n})\le n\varepsilon_q(\alpha),\qquad(119)$$
--   $$0\le C^{(1)}_\alpha(\mathcal N^{\otimes n})-C^{(1)}(\mathcal N^{\otimes n})\le n\varepsilon_c(\alpha).\qquad(120)$$
--   Consequently, $0\le Q_\alpha(\mathcal N)-Q(\mathcal N)\le\varepsilon_q(\alpha)$ and $0\le C_\alpha(\mathcal N)-C(\mathcal N)\le\varepsilon_c(\alpha)$.
--
--   Differences from the source:
--   - encoding: a finite-dimensional quantum channel $\mathcal N:A\to B$ → a Stinespring isometry `U : Matrix (B × E) A ℂ` with `Uᴴ * U = 1`, $\mathcal N=\mathrm{Tr}_E(U\cdot U^\dagger)$, $\mathcal N^{\otimes n}$ given by the product isometry `tensorPow U n`; reason: every finite-dimensional channel has a Stinespring dilation, so quantifying over finite E and isometries U is quantifying over every channel; the paper fixes such a dilation (pp. 5-6)
--   - encoding: the regularized quantities $Q,C,Q_\alpha,C_\alpha$ defined as $\lim_n\frac1n(\cdot)$ of the one-shot quantities of $\mathcal N^{\otimes n}$ → `Qreg`, `Creg`, `Qalpha`, `Calpha` defined as $\sup_{n\ge1}\frac1n(\cdot)$; reason: all four one-shot quantities are superadditive under product inputs, so by Fekete's lemma the limits exist and equal these suprema (for the Rényi ones this is the content of Eqs. (6)-(7) and (B3)-(B5))
--   - encoding: infima over density operators $\sigma_B$ in (4), (11), (30) → infima over positive definite density operators $\sigma_B$ (`IsPosDefDensity`), on which $\tilde D_\alpha$ is finite; reason: same value: $\tilde D_\alpha(\rho\|\sigma)=+\infty$ unless $\mathrm{supp}\,\rho\subseteq\mathrm{supp}\,\sigma$, and $\sigma_\varepsilon=(1-\varepsilon)\sigma+\varepsilon I/d\ge(1-\varepsilon)\sigma$ gives $\tilde D_\alpha(\rho\|\sigma_\varepsilon)\le\tilde D_\alpha(\rho\|\sigma)-\log(1-\varepsilon)$
-- source:
--   Hao-Chung Cheng and Marco Tomamichel, No information transmission through quantum channels above capacity, arXiv:2609.08998v1, Proposition 14, p. 19, Eqs. (117)-(120)

import Mathlib
import Definitions.hex_19.hex_db.Def_QCapStrongConverse_Basic
import Definitions.hex_f4.hex_e0.Def_QCapStrongConverse_Channels

open Matrix Filter
open scoped ComplexOrder Kronecker Topology

namespace QCapStrongConverse

/-- **Proposition 14 (Finite-block continuity bounds).** arXiv:2609.08998v1, Proposition 14,
p. 19, Eqs. (117)–(120). Let `dim B, dim E ≥ 2` (dimensions of the given dilation `U`),
`κ = √(dim B − 1) + (dim B)^{1/4} √(dim E − 1)`, `s_α = (α − 1)/α` and let `α > 1` satisfy
`α ≤ 4κ/(4κ − 1)`. Then for every `n ≥ 1`
`0 ≤ Q^{(1)}_α(𝒩^{⊗n}) − Q^{(1)}(𝒩^{⊗n}) ≤ nε_q(α)` (119) and
`0 ≤ C^{(1)}_α(𝒩^{⊗n}) − C^{(1)}(𝒩^{⊗n}) ≤ nε_c(α)` (120), with
`ε_q(α) = 2κs_α log[((dim B)² − 1)((dim E)² − 1)] + 2h₂(2κs_α)` (117) and
`ε_c(α) = 4κs_α log((dim B)² − 1) + 2h₂(2κs_α)` (118); consequently
`0 ≤ Q_α(𝒩) − Q(𝒩) ≤ ε_q(α)` and `0 ≤ C_α(𝒩) − C(𝒩) ≤ ε_c(α)`. -/
theorem proposition_14 {A B E : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E]
    (U : Matrix (B × E) A ℂ) (hU : IsIsometry U)
    (hB : 2 ≤ Fintype.card B) (hE : 2 ≤ Fintype.card E) (α : ℝ) (hα : 1 < α)
    (hακ : α ≤ 4 * kappa (Fintype.card B) (Fintype.card E) /
      (4 * kappa (Fintype.card B) (Fintype.card E) - 1)) :
    (∀ n : ℕ, 1 ≤ n →
      (0 ≤ Q1alpha (tensorPow U n) α - Q1 (tensorPow U n) ∧
        Q1alpha (tensorPow U n) α - Q1 (tensorPow U n) ≤
          n * epsQ (Fintype.card B) (Fintype.card E) α) ∧
      (0 ≤ C1alpha (tensorPow U n) α - C1 (tensorPow U n) ∧
        C1alpha (tensorPow U n) α - C1 (tensorPow U n) ≤
          n * epsC (Fintype.card B) (Fintype.card E) α)) ∧
    (0 ≤ Qalpha U α - Qreg U ∧ Qalpha U α - Qreg U ≤ epsQ (Fintype.card B) (Fintype.card E) α) ∧
    (0 ≤ Calpha U α - Creg U ∧ Calpha U α - Creg U ≤ epsC (Fintype.card B) (Fintype.card E) α) := by sorry

end QCapStrongConverse

-- Prove2me | Theorems.hex_ce.hex_e7.Thm_QCapStrongConverse_eq_6_7
-- name    : QCapStrongConverse.eq_6_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:09:17.140953+00:00
-- url     : https://prove2.me/theorems/cee778ea-488a-5f11-8e88-fbed504cb6c4
-- title:
--   Eqs. (6)-(7) — superadditivity of $Q^{(1)}_\alpha(\mathcal N^{\otimes n})$, existence of $Q_\alpha(\mathcal N)$ and $Q^{(1)}_\alpha(\mathcal N^{\otimes n})\le nQ_\alpha(\mathcal N)$
-- statement:
--   Let $\alpha>1$. Product inputs give
--   $$Q^{(1)}_\alpha(\mathcal N^{\otimes(n+m)})\ge Q^{(1)}_\alpha(\mathcal N^{\otimes n})+Q^{(1)}_\alpha(\mathcal N^{\otimes m})\qquad(7)$$
--   for all $n,m\ge1$; by Fekete's lemma the limit $Q_\alpha(\mathcal N)=\lim_{n\to\infty}\frac1nQ^{(1)}_\alpha(\mathcal N^{\otimes n})$ in (6) exists, and $Q^{(1)}_\alpha(\mathcal N^{\otimes n})\le nQ_\alpha(\mathcal N)$ for every $n\ge1$.
--
--   Differences from the source:
--   - encoding: a finite-dimensional quantum channel $\mathcal N:A\to B$ → a Stinespring isometry `U : Matrix (B × E) A ℂ` with `Uᴴ * U = 1`, $\mathcal N=\mathrm{Tr}_E(U\cdot U^\dagger)$, $\mathcal N^{\otimes n}$ given by the product isometry `tensorPow U n`; reason: every finite-dimensional channel has a Stinespring dilation, so quantifying over finite E and isometries U is quantifying over every channel; the paper fixes such a dilation (pp. 5-6)
--   - encoding: infima over density operators $\sigma_B$ in (4), (11), (30) → infima over positive definite density operators $\sigma_B$ (`IsPosDefDensity`), on which $\tilde D_\alpha$ is finite; reason: same value: $\tilde D_\alpha(\rho\|\sigma)=+\infty$ unless $\mathrm{supp}\,\rho\subseteq\mathrm{supp}\,\sigma$, and $\sigma_\varepsilon=(1-\varepsilon)\sigma+\varepsilon I/d\ge(1-\varepsilon)\sigma$ gives $\tilde D_\alpha(\rho\|\sigma_\varepsilon)\le\tilde D_\alpha(\rho\|\sigma)-\log(1-\varepsilon)$
--   - encoding: $Q_\alpha(\mathcal N):=\lim_n\frac1nQ^{(1)}_\alpha(\mathcal N^{\otimes n})$ (6) → `Qalpha U α` $=\sup_{n\ge1}\frac1nQ^{(1)}_\alpha(\mathcal N^{\otimes n})$ and the clause `Tendsto (fun n => Q1alpha (tensorPow U (n+1)) α / (n+1)) atTop (𝓝 (Qalpha U α))`; reason: the Tendsto clause states that the limit exists and equals the supremum, which is what Fekete's lemma gives
-- source:
--   Hao-Chung Cheng and Marco Tomamichel, No information transmission through quantum channels above capacity, arXiv:2609.08998v1, Eqs., p. 4, Eqs. (6)-(7)

import Mathlib
import Definitions.hex_19.hex_db.Def_QCapStrongConverse_Basic
import Definitions.hex_f4.hex_e0.Def_QCapStrongConverse_Channels

open Matrix Filter
open scoped ComplexOrder Kronecker Topology

namespace QCapStrongConverse

/-- **Eqs. (6)–(7) (existence of the Rényi quantum capacity).** arXiv:2609.08998v1, Eqs. (6)–(7),
p. 4. For `α > 1`: (7) `Q^{(1)}_α(𝒩^{⊗(n+m)}) ≥ Q^{(1)}_α(𝒩^{⊗n}) + Q^{(1)}_α(𝒩^{⊗m})` for all
`n, m ≥ 1`; (6) the limit `lim_n (1/n) Q^{(1)}_α(𝒩^{⊗n})` exists and equals `Q_α(𝒩)`; and
`Q^{(1)}_α(𝒩^{⊗n}) ≤ n Q_α(𝒩)` for every `n ≥ 1`. -/
theorem eq_6_7 {A B E : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E]
    (U : Matrix (B × E) A ℂ) (hU : IsIsometry U) (α : ℝ) (hα : 1 < α) :
    (∀ n m : ℕ, 1 ≤ n → 1 ≤ m →
      Q1alpha (tensorPow U n) α + Q1alpha (tensorPow U m) α ≤ Q1alpha (tensorPow U (n + m)) α) ∧
    Tendsto (fun n : ℕ => Q1alpha (tensorPow U (n + 1)) α / ((n : ℝ) + 1)) atTop
      (𝓝 (Qalpha U α)) ∧
    ∀ n : ℕ, 1 ≤ n → Q1alpha (tensorPow U n) α ≤ n * Qalpha U α := by sorry

end QCapStrongConverse

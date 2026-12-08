-- Prove2me | Theorems.hex_90.hex_dc.Thm_QCapStrongConverse_proposition_18
-- name    : QCapStrongConverse.proposition_18
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:12:14.355666+00:00
-- url     : https://prove2.me/theorems/90dc4ed9-23d6-52af-8748-30614763922a
-- title:
--   Proposition 18 — the entanglement-generation exponent: upper bound (C14), its regularized form (C15) and equality in (24)
-- statement:
--   For every finite-dimensional quantum channel $\mathcal N$ and $r\ge0$,
--   $$E_{sc,eg}(r,\mathcal N)\le\inf_{k\ge1}\sup_{\alpha>1}\frac{\alpha-1}{\alpha}\Big[r-\frac1kQ^{(1)}_\alpha(\mathcal N^{\otimes k})\Big]\qquad(C14)$$
--   $$=\sup_{\alpha>1}\frac{\alpha-1}{\alpha}[r-Q_\alpha(\mathcal N)].\qquad(C15)$$
--   Consequently, equality holds in (24): $E_{sc,eg}(r,\mathcal N)=\sup_{\alpha>1}\frac{\alpha-1}{\alpha}[r-Q_\alpha(\mathcal N)]$. In Lean: (i) the limit exists and satisfies (C14); (ii) the equality (C14) = (C15); (iii) the limit equals (C15).
--
--   Differences from the source:
--   - encoding: a finite-dimensional quantum channel $\mathcal N:A\to B$ → a Stinespring isometry `U : Matrix (B × E) A ℂ` with `Uᴴ * U = 1`, $\mathcal N=\mathrm{Tr}_E(U\cdot U^\dagger)$, $\mathcal N^{\otimes n}$ given by the product isometry `tensorPow U n`; reason: every finite-dimensional channel has a Stinespring dilation, so quantifying over finite E and isometries U is quantifying over every channel; the paper fixes such a dilation (pp. 5-6)
--   - encoding: the regularized quantities $Q,C,Q_\alpha,C_\alpha$ defined as $\lim_n\frac1n(\cdot)$ of the one-shot quantities of $\mathcal N^{\otimes n}$ → `Qreg`, `Creg`, `Qalpha`, `Calpha` defined as $\sup_{n\ge1}\frac1n(\cdot)$; reason: all four one-shot quantities are superadditive under product inputs, so by Fekete's lemma the limits exist and equal these suprema (for the Rényi ones this is the content of Eqs. (6)-(7) and (B3)-(B5))
--   - encoding: infima over density operators $\sigma_B$ in (4), (11), (30) → infima over positive definite density operators $\sigma_B$ (`IsPosDefDensity`), on which $\tilde D_\alpha$ is finite; reason: same value: $\tilde D_\alpha(\rho\|\sigma)=+\infty$ unless $\mathrm{supp}\,\rho\subseteq\mathrm{supp}\,\sigma$, and $\sigma_\varepsilon=(1-\varepsilon)\sigma+\varepsilon I/d\ge(1-\varepsilon)\sigma$ gives $\tilde D_\alpha(\rho\|\sigma_\varepsilon)\le\tilde D_\alpha(\rho\|\sigma)-\log(1-\varepsilon)$
--   - encoding: the bound $E_{sc,eg}(r,\mathcal N)\le X$ for the limit (22) → the sequence $-\frac1n\log F^\star_{eg}(n,r)$ converges to some $E$ with $E\le X$; reason: $E_{sc,eg}$ is defined as this limit, whose existence (Eqs. (22)-(23)) the paper establishes before using it; stating the existence with the bound avoids a junk value
--   - encoding: a quantum channel (input space of dimension at least one) → `[Nonempty A]`; reason: excludes only the zero-dimensional input space, which is not a quantum system; without it no code exists and the formula side is not the exponent
-- source:
--   Hao-Chung Cheng and Marco Tomamichel, No information transmission through quantum channels above capacity, arXiv:2609.08998v1, Proposition 18, p. 25, Eqs. (C14)-(C15)

import Mathlib
import Definitions.hex_19.hex_db.Def_QCapStrongConverse_Basic
import Definitions.hex_f4.hex_e0.Def_QCapStrongConverse_Channels
import Definitions.hex_5d.hex_d2.Def_QCapStrongConverse_Codes

open Matrix Filter
open scoped ComplexOrder Kronecker Topology

namespace QCapStrongConverse

/-- **Proposition 18 (Entanglement-generation exponent).** arXiv:2609.08998v1, Proposition 18,
p. 25, Eqs. (C14)–(C15). For every finite-dimensional quantum channel `𝒩` and `r ≥ 0`:
(C14) `E_sc,eg(r, 𝒩) ≤ inf_{k ≥ 1} sup_{α > 1} ((α − 1)/α)[r − (1/k) Q^{(1)}_α(𝒩^{⊗k})]`;
(C15) this infimum equals `sup_{α > 1} ((α − 1)/α)[r − Q_α(𝒩)]`; consequently equality holds in
(24): `E_sc,eg(r, 𝒩) = sup_{α > 1} ((α − 1)/α)[r − Q_α(𝒩)]`. -/
theorem proposition_18 {A B E : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] [Nonempty A]
    (U : Matrix (B × E) A ℂ) (hU : IsIsometry U) (r : ℝ) (hr : 0 ≤ r) :
    (∃ Esc : ℝ, Tendsto (egExpSeq U r) atTop (𝓝 Esc) ∧
      Esc ≤ ⨅ k : ℕ, expFormula (fun α => Q1alpha (tensorPow U (k + 1)) α / ((k : ℝ) + 1)) r) ∧
    (⨅ k : ℕ, expFormula (fun α => Q1alpha (tensorPow U (k + 1)) α / ((k : ℝ) + 1)) r) =
      expFormula (Qalpha U) r ∧
    Tendsto (egExpSeq U r) atTop (𝓝 (expFormula (Qalpha U) r)) := by sorry

end QCapStrongConverse

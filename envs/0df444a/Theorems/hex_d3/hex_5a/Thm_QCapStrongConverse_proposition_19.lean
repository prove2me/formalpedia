-- Prove2me | Theorems.hex_d3.hex_5a.Thm_QCapStrongConverse_proposition_19
-- name    : QCapStrongConverse.proposition_19
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:11:46.90666+00:00
-- url     : https://prove2.me/theorems/d35a7584-9156-5b73-be84-b1c66cb5c901
-- title:
--   Proposition 19 — the classical strong-converse exponent equals its block formula (E3) and its regularized Rényi formula (E4)
-- statement:
--   For every finite-dimensional quantum channel $\mathcal N$ and $r\ge0$,
--   $$E_{sc,c}(r,\mathcal N)=\inf_{k\ge1}\sup_{\alpha>1}\frac{\alpha-1}{\alpha}\Big[r-\frac1kC^{(1)}_\alpha(\mathcal N^{\otimes k})\Big]\qquad(E3)$$
--   $$=\sup_{\alpha>1}\frac{\alpha-1}{\alpha}[r-C_\alpha(\mathcal N)].\qquad(E4)$$
--   The paper's proof uses Mosonyi–Ogawa [31, Theorem VI.1]; it is not a hypothesis of the statement.
--
--   Differences from the source:
--   - encoding: a finite-dimensional quantum channel $\mathcal N:A\to B$ → a Stinespring isometry `U : Matrix (B × E) A ℂ` with `Uᴴ * U = 1`, $\mathcal N=\mathrm{Tr}_E(U\cdot U^\dagger)$, $\mathcal N^{\otimes n}$ given by the product isometry `tensorPow U n`; reason: every finite-dimensional channel has a Stinespring dilation, so quantifying over finite E and isometries U is quantifying over every channel; the paper fixes such a dilation (pp. 5-6)
--   - encoding: the regularized quantities $Q,C,Q_\alpha,C_\alpha$ defined as $\lim_n\frac1n(\cdot)$ of the one-shot quantities of $\mathcal N^{\otimes n}$ → `Qreg`, `Creg`, `Qalpha`, `Calpha` defined as $\sup_{n\ge1}\frac1n(\cdot)$; reason: all four one-shot quantities are superadditive under product inputs, so by Fekete's lemma the limits exist and equal these suprema (for the Rényi ones this is the content of Eqs. (6)-(7) and (B3)-(B5))
--   - encoding: infima over density operators $\sigma_B$ in (4), (11), (30) → infima over positive definite density operators $\sigma_B$ (`IsPosDefDensity`), on which $\tilde D_\alpha$ is finite; reason: same value: $\tilde D_\alpha(\rho\|\sigma)=+\infty$ unless $\mathrm{supp}\,\rho\subseteq\mathrm{supp}\,\sigma$, and $\sigma_\varepsilon=(1-\varepsilon)\sigma+\varepsilon I/d\ge(1-\varepsilon)\sigma$ gives $\tilde D_\alpha(\rho\|\sigma_\varepsilon)\le\tilde D_\alpha(\rho\|\sigma)-\log(1-\varepsilon)$
--   - encoding: $E_{sc,eg}(r,\mathcal N)=\lim_n-\frac1n\log F^\star_{eg}(n,r)$ and $E_{sc,c}(r,\mathcal N)=\lim_n-\frac1n\log P^\star_s(n,r)$ → `Tendsto (egExpSeq U r) atTop (𝓝 ·)` and `Tendsto (cExpSeq U r) atTop (𝓝 ·)`, the sequences indexed from $n=1$; reason: Tendsto states existence and value of the limit together, as the paper's lim does
--   - encoding: a quantum channel (input space of dimension at least one) → `[Nonempty A]`; reason: excludes only the zero-dimensional input space, which is not a quantum system; without it no code exists and the formula side is not the exponent
-- source:
--   Hao-Chung Cheng and Marco Tomamichel, No information transmission through quantum channels above capacity, arXiv:2609.08998v1, Proposition 19, p. 27, Eqs. (E3)-(E4)

import Mathlib
import Definitions.hex_19.hex_db.Def_QCapStrongConverse_Basic
import Definitions.hex_f4.hex_e0.Def_QCapStrongConverse_Channels
import Definitions.hex_5d.hex_d2.Def_QCapStrongConverse_Codes

open Matrix Filter
open scoped ComplexOrder Kronecker Topology

namespace QCapStrongConverse

/-- **Proposition 19 (Consequence of Mosonyi–Ogawa).** arXiv:2609.08998v1, Proposition 19, p. 27,
Eqs. (E3)–(E4). For every finite-dimensional quantum channel `𝒩` and `r ≥ 0`,
`E_sc,c(r, 𝒩) = inf_{k ≥ 1} sup_{α > 1} ((α − 1)/α)[r − (1/k) C^{(1)}_α(𝒩^{⊗k})]` (E3)
`= sup_{α > 1} ((α − 1)/α)[r − C_α(𝒩)]` (E4); `E_sc,c` is the limit (23). -/
theorem proposition_19 {A B E : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] [Nonempty A]
    (U : Matrix (B × E) A ℂ) (hU : IsIsometry U) (r : ℝ) (hr : 0 ≤ r) :
    Tendsto (cExpSeq U r) atTop
      (𝓝 (⨅ k : ℕ, expFormula (fun α => C1alpha (tensorPow U (k + 1)) α / ((k : ℝ) + 1)) r)) ∧
    (⨅ k : ℕ, expFormula (fun α => C1alpha (tensorPow U (k + 1)) α / ((k : ℝ) + 1)) r) =
      expFormula (Calpha U) r := by sorry

end QCapStrongConverse

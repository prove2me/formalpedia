-- Prove2me | Theorems.hex_d9.hex_b2.Thm_CityPRS_haar_density
-- name    : CityPRS.haar_density
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T20:20:52.738868+00:00
-- url     : https://prove2.me/theorems/d9b2f957-5414-5121-a3a5-54ced583d50c
-- title:
--   The Haar $t$-copy moment $\Pi_{\mathrm{sym}}/\binom{d+t-1}{t}$ is a density matrix
-- statement:
--   For $d\ge1$ and $t\ge0$, let $\Pi_{\mathrm{sym}}=\frac1{t!}\sum_{\sigma\in S_t}P_\sigma$ be the symmetrizer on $(\mathbb{C}^d)^{\otimes t}$, where $P_\sigma$ permutes the tensor factors. Then
--   $$\mathrm{haar}_t=\binom{d+t-1}{t}^{-1}\Pi_{\mathrm{sym}}$$
--   is positive semidefinite with trace $1$; equivalently $\operatorname{tr}\Pi_{\mathrm{sym}}=\dim\mathrm{Sym}^t(\mathbb{C}^d)=\binom{d+t-1}{t}$. This confirms that the ideal world of the PRS definition is a genuine quantum state.
-- source:
--   Harrow, The Church of the Symmetric Subspace, https://arxiv.org/abs/1308.6595, Proposition 1–2

import Mathlib
import Definitions.hex_4a.hex_14.Def_CityPRS

namespace CityPRS

open scoped BigOperators Matrix ComplexOrder

/-- **The ideal Haar `t`-copy state is a density matrix.** For `d ≥ 1`, `haar t d` is positive
semidefinite with trace `1` (equivalently, `dim Sym^t(ℂ^d) = C(d+t−1, t)`). -/
theorem haar_density (t d : ℕ) (hd : 0 < d) :
    (haar t d).PosSemidef ∧ (haar t d).trace = 1 := by
  sorry

end CityPRS

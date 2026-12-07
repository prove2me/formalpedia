-- Prove2me | Theorems.hex_b4.hex_c3.Thm_CityPRS_haar_marginal
-- name    : CityPRS.haar_marginal
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T20:20:52.830026+00:00
-- url     : https://prove2.me/theorems/b4c38ede-7cb8-5c8b-b710-9239bbe18c28
-- title:
--   The one-copy marginal of the Haar moment is maximally mixed
-- statement:
--   For $d\ge1$, $t\ge0$ and every operator $P$ on $\mathbb{C}^d$,
--   $$\operatorname{tr}\bigl((1^{\otimes t}\otimes P)\,\mathrm{haar}_{t+1}\bigr)=\frac{\operatorname{tr}P}{d},$$
--   where $\mathrm{haar}_{t+1}=\Pi_{\mathrm{sym}}/\binom{d+t}{t+1}$ is the $(t+1)$-copy Haar moment. Equivalently, the last copy of the ideal $(t+1)$-copy state is maximally mixed. This bounds the ideal-world success of an inverter that is checked on a fresh copy.
-- source:
--   Harrow, The Church of the Symmetric Subspace, https://arxiv.org/abs/1308.6595; used in Morimae–Yamakawa, CRYPTO 2022, https://arxiv.org/abs/2112.06369 (PRS ⇒ OWSG)

import Mathlib
import Definitions.hex_4a.hex_14.Def_CityPRS

namespace CityPRS

open scoped BigOperators Matrix ComplexOrder

/-- **One-copy marginal of the Haar moment.** For `d ≥ 1` and every operator `P` on one copy,
`tr((1^{⊗t} ⊗ P) · haar (t+1) d) = tr(P) / d`: the last copy of the ideal `(t+1)`-copy state
is maximally mixed. -/
theorem haar_marginal (t d : ℕ) (hd : 0 < d) (P : Matrix (Fin d) (Fin d) ℂ) :
    (onLast (t := t) P * haar (t + 1) d).trace = P.trace / d := by
  sorry

end CityPRS

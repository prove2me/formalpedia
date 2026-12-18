-- Prove2me | Theorems.hex_9b.hex_b9.Thm_RiskBasedADL_leverage_ordering_price_independent
-- name    : RiskBasedADL.leverage_ordering_price_independent
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:16:33.674681+00:00
-- url     : https://prove2.me/theorems/9bb940fc-5b56-50e1-bd7b-3cbd674e5372
-- title:
--   Proposition 2.5 — the leverage ordering of two accounts does not depend on the price
-- statement:
--   Under the standing Assumptions 2.1–2.2, take two accounts $i,j$ and prices $p,p'>0$ at which both accounts are solvent ($E_i(\cdot),E_j(\cdot)>0$). With $\ell_i(p)=p\,q_i/E_i(p)$ and $E_i(p)=q_i(p^{(e)}_i-p)+m_i$:
--   $$\ell_i(p)\ge\ell_j(p)\iff\ell_i(p')\ge\ell_j(p').$$
--
--   Differences from the source: none.
-- source:
--   Campbell, Hey, Moallemi, Nutz, Risk-Based Auto-Deleveraging, arXiv:2603.15963v2, Proposition 2.5, p. 11

import Mathlib
import Definitions.hex_c0.hex_f7.Def_RiskBasedADL_SingleAsset

namespace RiskBasedADL

/-- **Proposition 2.5** (Price-independence of leverage ordering; arXiv:2603.15963v2, Proposition 2.5, p. 11). For
any two accounts `i` and `j`, with the pre-ADL leverage `ℓᵢ(p) = p qᵢ / Eᵢ(p)` and
`Eᵢ(p) = qᵢ (p^(e)_i − p) + mᵢ`: for any prices `p, p' > 0` at which both accounts are solvent,
`ℓᵢ(p) ≥ ℓⱼ(p)` iff `ℓᵢ(p') ≥ ℓⱼ(p')`. Assumptions 2.1–2.2 are the standing assumptions of
Section 2. -/
theorem leverage_ordering_price_independent {n : ℕ} (M : SingleAssetModel n) (h21 : M.Assumption21) (h22 : M.Assumption22)
    (i j : Fin n) (p p' : ℝ) (hp : 0 < p) (hp' : 0 < p')
    (hip : 0 < M.EAt i p) (hjp : 0 < M.EAt j p) (hip' : 0 < M.EAt i p') (hjp' : 0 < M.EAt j p') :
    M.levAt j p ≤ M.levAt i p ↔ M.levAt j p' ≤ M.levAt i p' := by sorry

end RiskBasedADL

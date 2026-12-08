-- Prove2me | Theorems.hex_d2.hex_ff.Thm_GenEntropies_proposition_3_1
-- name    : GenEntropies.proposition_3_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:05:37.531032+00:00
-- url     : https://prove2.me/theorems/d2ff67d4-b404-528f-a356-af4fe9ab92fc
-- title:
--   Proposition 3.1 (positivity): $D^\epsilon_H(\rho\|\sigma)\ge0$ for states, with equality if $\rho=\sigma$
-- statement:
--   For states $\rho,\sigma\in\mathcal S(\mathcal H)$ and $0<\varepsilon\le1$: $D^\varepsilon_H(\rho\|\sigma)\ge0$, and $D^\varepsilon_H(\rho\|\rho)=0$.
--
--   Differences from the source:
--   - reading: ε unstated in the proposition → 0 < ε ≤ 1; reason: the paper's standing range (Section 1.2), ε = 0 excluded by the 1/ε of (5)
--   - encoding: D^ε_H, D_min, D_max and the entropies as extended reals with the conventions of Eq. (5)-(14) left implicit → EReal values: D^ε_H = −∞ when no test is feasible and +∞ when the optimal type-II weight is 0; D_min = +∞ when √ρ√σ = 0; D_max = +∞ when no λ exists; smoothed and conditional entropies as sup/inf in EReal; reason: Lean convention; on every instance where the printed quantities are finite the values agree
-- source:
--   Dupuis, Krämer, Faist, Renes, Renner, Generalized Entropies, arXiv:1211.3141v2, Proposition 3.1, p. 8

import Mathlib
import Definitions.hex_61.hex_10.Def_GenEntropies_Entropies

set_option autoImplicit false

open Matrix ComplexOrder Kronecker MatrixMap Filter Topology

namespace GenEntropies

/-- Proposition 3.1 (Positivity), arXiv:1211.3141v2, p. 8, Eq. (19). For states `ρ, σ` and
`0 < ε ≤ 1`: `D^ε_H(ρ‖σ) ≥ 0`, with equality if `ρ = σ`. -/
theorem proposition_3_1 {d : Type*} [Fintype d] [DecidableEq d] (ρ σ : Matrix d d ℂ)
    (hρ : IsState ρ) (hσ : IsState σ) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    0 ≤ DH ε ρ σ ∧ DH ε ρ ρ = 0 := by sorry

end GenEntropies

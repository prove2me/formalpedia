-- Prove2me | Theorems.hex_c4.hex_53.Thm_GenEntropies_proposition_3_6
-- name    : GenEntropies.proposition_3_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:05:25.35065+00:00
-- url     : https://prove2.me/theorems/c4531980-b3db-5aad-b13d-53239f0a5720
-- title:
--   Proposition 3.6 (data processing): $H^\epsilon_H(A|B)_\rho\le H^\epsilon_H(A'|B')_\tau$ for $\tau=(\mathcal E\otimes\mathcal F)(\rho)$, $\mathcal E$ sub-unital TP-CPM, $\mathcal F$ TP-CPM
-- statement:
--   For a state $\rho_{AB}$, a sub-unital TP-CPM $\mathcal E:A\to A'$, a TP-CPM $\mathcal F:B\to B'$, $\tau_{A'B'}=(\mathcal E\otimes\mathcal F)(\rho_{AB})$ and $0<\varepsilon\le1$: $H^\varepsilon_H(A|B)_\rho\le H^\varepsilon_H(A'|B')_\tau$.
--
--   Differences from the source:
--   - reading: τ = E ∘ F(ρ_AB) → (E ⊗ₖₘ F)(ρ_AB); reason: E acts on A and F on B, so the composition is the tensor product of maps (as in (39))
--   - reading: ε unstated → 0 < ε ≤ 1; reason: the standing range
--   - encoding: D^ε_H, D_min, D_max and the entropies as extended reals with the conventions of Eq. (5)-(14) left implicit → EReal values: D^ε_H = −∞ when no test is feasible and +∞ when the optimal type-II weight is 0; D_min = +∞ when √ρ√σ = 0; D_max = +∞ when no λ exists; smoothed and conditional entropies as sup/inf in EReal; reason: Lean convention; on every instance where the printed quantities are finite the values agree
-- source:
--   Dupuis, Krämer, Faist, Renes, Renner, Generalized Entropies, arXiv:1211.3141v2, Proposition 3.6, p. 10

import Mathlib
import Definitions.hex_61.hex_10.Def_GenEntropies_Entropies

set_option autoImplicit false

open Matrix ComplexOrder Kronecker MatrixMap Filter Topology

namespace GenEntropies

/-- Proposition 3.6 (Data processing inequality), arXiv:1211.3141v2, p. 10, Eq. (38). For a state
`ρ_AB`, a sub-unital TP-CPM `E : A → A'`, a TP-CPM `F : B → B'`, `τ_{A'B'} = (E ⊗ F)(ρ_AB)` and
`0 < ε ≤ 1`: `H^ε_H(A|B)_ρ ≤ H^ε_H(A'|B')_τ`. -/
theorem proposition_3_6 {a b a' b' : Type*} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] [Fintype a'] [DecidableEq a'] [Fintype b'] [DecidableEq b']
    (E : MatrixMap a a' ℂ) (F : MatrixMap b b' ℂ) (hE : IsTPCPM E) (hEu : IsSubUnital E)
    (hF : IsTPCPM F) (ρ : Matrix (a × b) (a × b) ℂ) (hρ : IsState ρ) (ε : ℝ) (hε : 0 < ε)
    (hε1 : ε ≤ 1) : HH ε ρ ≤ HH ε ((E ⊗ₖₘ F) ρ) := by sorry

end GenEntropies

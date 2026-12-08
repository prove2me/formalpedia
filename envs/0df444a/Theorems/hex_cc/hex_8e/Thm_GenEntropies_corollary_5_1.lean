-- Prove2me | Theorems.hex_cc.hex_8e.Thm_GenEntropies_corollary_5_1
-- name    : GenEntropies.corollary_5_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:05:53.988258+00:00
-- url     : https://prove2.me/theorems/cc8e96aa-f2ce-5538-a8bd-e5762ae3ebb8
-- title:
--   Corollary 5.1 (chain rule): $H^{\epsilon+\sqrt{8\epsilon'}}_H(AB|C)_\rho\ge H^\epsilon_H(A|BC)_\rho+H^{\epsilon'}_H(B|C)_\rho-\log\frac{\epsilon+\sqrt{2\epsilon'}}{\epsilon}$
-- statement:
--   For every normalized state $\rho_{ABC}$ and $\varepsilon,\varepsilon'>0$:
--   $$H^{\varepsilon+\sqrt{8\varepsilon'}}_H(AB|C)_\rho\ge H^\varepsilon_H(A|BC)_\rho+H^{\varepsilon'}_H(B|C)_\rho-\log\frac{\varepsilon+\sqrt{2\varepsilon'}}{\varepsilon}.\quad(85)$$
--
--   Differences from the source:
--   - reading: H^ε(A|BC)_ρ and H^{ε′}(B|C)_ρ on the right of (85) → HH ε and HH ε′, the hypothesis-testing entropies H^ε_H, H^{ε′}_H; reason: the proof, (86)-(87), uses D^ε_H and D^{ε′}_H; the paper writes H^ε and H^ε_H interchangeably
--   - encoding: ρ_ABC on H_A ⊗ H_B ⊗ H_C → ρ on A × (B × C); H(AB|C) evaluated on the regrouping (A × B) × C by Equiv.prodAssoc; ρ_BC = Tr_A ρ; reason: the canonical identification of the tensor product
--   - encoding: the sum of entropies → EReal addition; reason: H^ε_H(B|C) > −∞ always (supp ρ_BC ⊆ supp 1_B ⊗ ρ_C), and when ε > 1 or ε′ > 1 the left side is +∞ (ε + √(8ε′) > 1), so no ⊥ + ⊤ case arises
--   - encoding: D^ε_H, D_min, D_max and the entropies as extended reals with the conventions of Eq. (5)-(14) left implicit → EReal values: D^ε_H = −∞ when no test is feasible and +∞ when the optimal type-II weight is 0; D_min = +∞ when √ρ√σ = 0; D_max = +∞ when no λ exists; smoothed and conditional entropies as sup/inf in EReal; reason: Lean convention; on every instance where the printed quantities are finite the values agree
-- source:
--   Dupuis, Krämer, Faist, Renes, Renner, Generalized Entropies, arXiv:1211.3141v2, Corollary 5.1, p. 14

import Mathlib
import Definitions.hex_61.hex_10.Def_GenEntropies_Entropies

set_option autoImplicit false

open Matrix ComplexOrder Kronecker MatrixMap Filter Topology

namespace GenEntropies

/-- Corollary 5.1 (Chain rule for `H^ε_H`), arXiv:1211.3141v2, p. 14, Eq. (85). For a normalized
state `ρ_ABC` and `ε, ε' > 0`:
`H^{ε+√(8ε')}_H(AB|C)_ρ ≥ H^ε_H(A|BC)_ρ + H^{ε'}_H(B|C)_ρ − log((ε + √(2ε'))/ε)`.
Here `ρ_ABC` is an operator on `A ⊗ (B ⊗ C)`, `H^ε_H(AB|C)` is evaluated on the regrouping
`(A ⊗ B) ⊗ C`, and `ρ_BC = Tr_A ρ_ABC`. -/
theorem corollary_5_1 {a b c : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] (ρ : Matrix (a × (b × c)) (a × (b × c)) ℂ) (hρ : IsState ρ)
    (ε ε' : ℝ) (hε : 0 < ε) (hε' : 0 < ε') :
    HH ε ρ + HH ε' (ptraceA ρ) - ((Real.logb 2 ((ε + Real.sqrt (2 * ε')) / ε) : ℝ) : EReal) ≤
      HH (ε + Real.sqrt (8 * ε'))
        (Matrix.reindex (Equiv.prodAssoc a b c).symm (Equiv.prodAssoc a b c).symm ρ) := by sorry

end GenEntropies

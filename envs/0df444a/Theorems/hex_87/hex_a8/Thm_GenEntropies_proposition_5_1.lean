-- Prove2me | Theorems.hex_87.hex_a8.Thm_GenEntropies_proposition_5_1
-- name    : GenEntropies.proposition_5_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:05:53.575217+00:00
-- url     : https://prove2.me/theorems/87a881ff-0067-5047-acf5-88b9fa61976b
-- title:
--   Proposition 5.1: $D^{\epsilon+\sqrt{2\epsilon'}}_H(\rho\|\sigma)\le D^\epsilon_H(\rho\|\xi)+D^{\epsilon'}_H(\xi\|\sigma)+\log\frac{\epsilon+\sqrt{2\epsilon'}}{\epsilon}$, $\xi=\mathcal E_G(\rho)$
-- statement:
--   Let $\rho,\sigma\in\mathcal S(\mathcal H)$, $G$ a finite group with a unitary representation $g\mapsto U_g$ such that $\sigma=\mathcal E_G(\sigma)$, and $\xi=\mathcal E_G(\rho)$, where $\mathcal E_G(X)=\frac1{|G|}\sum_gU_gXU_g^\dagger$. Then for $\varepsilon,\varepsilon'>0$:
--   $$D^{\varepsilon+\sqrt{2\varepsilon'}}_H(\rho\|\sigma)\le D^\varepsilon_H(\rho\|\xi)+D^{\varepsilon'}_H(\xi\|\sigma)+\log\frac{\varepsilon+\sqrt{2\varepsilon'}}{\varepsilon}.\quad(70)$$
--
--   Differences from the source:
--   - reading: a group G with unitary representation U_g → a finite group G and a monoid homomorphism U : G → U(H); reason: Section 5 assumes G finite for E_G (the remark on continuous groups is not part of the statement)
--   - encoding: the sum of the three terms → EReal addition; reason: for ε > 1 or ε′ > 1 the infeasible terms are −∞ and the left side is −∞ as well (ε + √(2ε′) > 1); the right side never adds −∞ to +∞ except when the left side is −∞
--   - encoding: D^ε_H, D_min, D_max and the entropies as extended reals with the conventions of Eq. (5)-(14) left implicit → EReal values: D^ε_H = −∞ when no test is feasible and +∞ when the optimal type-II weight is 0; D_min = +∞ when √ρ√σ = 0; D_max = +∞ when no λ exists; smoothed and conditional entropies as sup/inf in EReal; reason: Lean convention; on every instance where the printed quantities are finite the values agree
-- source:
--   Dupuis, Krämer, Faist, Renes, Renner, Generalized Entropies, arXiv:1211.3141v2, Proposition 5.1, p. 14

import Mathlib
import Definitions.hex_61.hex_10.Def_GenEntropies_Entropies

set_option autoImplicit false

open Matrix ComplexOrder Kronecker MatrixMap Filter Topology

namespace GenEntropies

/-- Proposition 5.1, arXiv:1211.3141v2, p. 14, Eq. (70). For states `ρ, σ`, a finite group `G` with
a unitary representation `U` such that `σ = E_G(σ)`, `ξ = E_G(ρ)` and `ε, ε' > 0`:
`D^{ε+√(2ε')}_H(ρ‖σ) ≤ D^ε_H(ρ‖ξ) + D^{ε'}_H(ξ‖σ) + log((ε + √(2ε'))/ε)`. -/
theorem proposition_5_1 {d G : Type*} [Fintype d] [DecidableEq d] [Group G] [Fintype G]
    (U : G →* Matrix.unitaryGroup d ℂ) (ρ σ : Matrix d d ℂ) (hρ : IsState ρ) (hσ : IsState σ)
    (hσG : twirl U σ = σ) (ε ε' : ℝ) (hε : 0 < ε) (hε' : 0 < ε') :
    DH (ε + Real.sqrt (2 * ε')) ρ σ ≤
      DH ε ρ (twirl U ρ) + DH ε' (twirl U ρ) σ +
        ((Real.logb 2 ((ε + Real.sqrt (2 * ε')) / ε) : ℝ) : EReal) := by sorry

end GenEntropies

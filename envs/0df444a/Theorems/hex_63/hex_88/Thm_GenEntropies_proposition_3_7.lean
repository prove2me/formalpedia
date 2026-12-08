-- Prove2me | Theorems.hex_63.hex_88.Thm_GenEntropies_proposition_3_7
-- name    : GenEntropies.proposition_3_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:06:04.429888+00:00
-- url     : https://prove2.me/theorems/63889c20-4bd8-534d-8ee3-34ab6d2f52d1
-- title:
--   Proposition 3.7 (AEP): $\lim_n\frac1nH^\epsilon_H(A^n|B^n)_{\rho^{\otimes n}}=H(A|B)_\rho$ for $0<\epsilon<1$
-- statement:
--   For a state $\rho_{AB}$ and $0<\varepsilon<1$: $\lim_{n\to\infty}\frac1nH^\varepsilon_H(A^n|B^n)_{\rho^{\otimes n}}=H(A|B)_\rho$ (40), the conditional von Neumann entropy $H(\rho_{AB})-H(\rho_B)$.
--
--   Differences from the source:
--   - reading: ρ unstated → ρ_AB a normalized state; reason: the setting of Section 3.3.2
--   - encoding: ρ^{⊗n} as a state on A^n B^n → tensorPowAB ρ n on (Fin n → a) × (Fin n → b); reason: the canonical regrouping (H_A ⊗ H_B)^{⊗n} ≅ H_A^{⊗n} ⊗ H_B^{⊗n}; its B^n marginal is ρ_B^{⊗n}
--   - encoding: lim_{n→∞} (1/n)· → Tendsto in EReal of ((1/n : ℝ) : EReal) * H_H over n ∈ ℕ to the real H(A|B); reason: the n = 0 term does not affect the limit
--   - encoding: D^ε_H, D_min, D_max and the entropies as extended reals with the conventions of Eq. (5)-(14) left implicit → EReal values: D^ε_H = −∞ when no test is feasible and +∞ when the optimal type-II weight is 0; D_min = +∞ when √ρ√σ = 0; D_max = +∞ when no λ exists; smoothed and conditional entropies as sup/inf in EReal; reason: Lean convention; on every instance where the printed quantities are finite the values agree
-- source:
--   Dupuis, Krämer, Faist, Renes, Renner, Generalized Entropies, arXiv:1211.3141v2, Proposition 3.7, p. 11

import Mathlib
import Definitions.hex_61.hex_10.Def_GenEntropies_Entropies

set_option autoImplicit false

open Matrix ComplexOrder Kronecker MatrixMap Filter Topology

namespace GenEntropies

/-- Proposition 3.7 (Asymptotic equipartition property), arXiv:1211.3141v2, p. 11, Eq. (40). For a
state `ρ_AB` and `0 < ε < 1`: `lim_{n→∞} (1/n) H^ε_H(A^n|B^n)_{ρ^{⊗n}} = H(A|B)_ρ`, the conditional
von Neumann entropy; `ρ^{⊗n}` is regrouped as an operator on `A^n ⊗ B^n`. -/
theorem proposition_3_7 {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : Matrix (a × b) (a × b) ℂ) (hρ : IsState ρ) (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) :
    Tendsto (fun n : ℕ => (((1 : ℝ) / n : ℝ) : EReal) * HH ε (tensorPowAB ρ n)) atTop
      (𝓝 ((condVN ρ : ℝ) : EReal)) := by sorry

end GenEntropies

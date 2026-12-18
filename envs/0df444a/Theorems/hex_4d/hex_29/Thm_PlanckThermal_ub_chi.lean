-- Prove2me | Theorems.hex_4d.hex_29.Thm_PlanckThermal_ub_chi
-- name    : PlanckThermal.ub_chi
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-07T09:13:32.573621+00:00
-- url     : https://prove2.me/theorems/4d2988e1-3cd0-5f63-9f06-5c575b3ca386
-- title:
--   Upper bound on $\chi$ (corrected: $\chi(\bar H,\delta,\varepsilon)\le\tfrac12-\tfrac{2\varepsilon}{\beta\delta}$, nontrivial only if $\varepsilon<\beta\delta/4$)
-- statement:
--   Let $\beta>0$, $\bar H$ Hermitian, $\delta>0$ and $\varepsilon\ge0$. Then
--
--   $$
--   \chi(\bar H,\delta,\varepsilon)\le\frac12-\frac{2\varepsilon}{\beta\delta},
--   $$
--
--   so $\chi(\bar H,\delta,\varepsilon)>0$ only if $\varepsilon<\beta\delta/4$: the tolerated error must be small enough to distinguish the thermal states the machine is asked to prepare. The bound rests on $D\big(\omega(\beta,H_1),\omega(\beta,H_2)\big)\le\beta\|H_1-H_2\|/4$ for all Hermitian $H_1,H_2$, which is stated as a third clause.
--
--   Differences from the source:
--   - correction: $\chi(\bar H,\delta,\varepsilon)\le\frac12-\frac{4\varepsilon}{\beta\delta}$ and "$\varepsilon\le\beta\delta/8$" → $\chi(\bar H,\delta,\varepsilon)\le\frac12-\frac{2\varepsilon}{\beta\delta}$, and $\chi>0\Rightarrow\varepsilon<\beta\delta/4$; reason: the printed bound is false: qubit, $\beta=1$, $\bar H=0$, $\delta=0.1$, $\varepsilon=10^{-3}$, $H_1=\mathrm{diag}(\delta/2,-\delta/2)=-H_2\in B_\delta$, $\|H_1-H_2\|=2\delta$ give the quotient $\approx0.4798>0.46=\frac12-\frac{4\varepsilon}{\beta\delta}$. The paper's own ingredients ($\|H_1-H_2\|\le2\delta$ in $B_\delta$, p. SM 8, and $2D/(\beta\|\Delta H\|)\le\frac12$, Figs. 2/S4) give $\frac12-\frac{4\varepsilon}{2\beta\delta}$, which is sharp (qubit, $p^*=\frac12$, $\delta\to0$ with $\varepsilon/\delta$ fixed)
--   - reading: accuracy and range parameters $\varepsilon$, $\delta$ → $\varepsilon\ge0$, $\delta>0$; reason: an error is nonnegative and a ball radius positive (Requirement 2)
--   - generalization: the bound on $\chi$ only → also the pairwise bound $D(\omega(\beta,H_1),\omega(\beta,H_2))\le\beta\|H_1-H_2\|/4$; reason: the ingredient $2D/(\beta\|\Delta H\|)\le\frac12$ the paper uses, stated as an extra clause; the $\chi$ clauses are unchanged
--   - encoding: $\lambda_{\max}(A)-\lambda_{\min}(A)$ (A.14) → supremum minus infimum of the Rayleigh quotient $\mathrm{Re}\langle v,Av\rangle$ over unit vectors; reason: for Hermitian $A$ these are its largest and smallest eigenvalues
--   - encoding: fidelity $F(\rho,\sigma)=(\mathrm{Tr}\sqrt{\sqrt\sigma\rho\sqrt\sigma})^2$ (A.1) → the published `WildeQIT.fidelity` $\|\sqrt\rho\sqrt\sigma\|_1^2$; reason: the two expressions agree on positive semidefinite matrices, the only arguments used
-- source:
--   Abiuso, Rolandi, Calsamiglia, Sekatski, Perarnau-Llobet, An information-theoretic proof of the Planckian bound for thermalization, arXiv:2506.19188v1, Upper bound on χ (Section III, after Eq. (6)), p. 3 (PDF p. 3)

import Mathlib
import Definitions.hex_fa.hex_e7.Def_PlanckThermal_Basic
import Definitions.hex_35.hex_67.Def_PlanckThermal_Machine

open Matrix
open scoped ComplexOrder

namespace PlanckThermal

/-- **Upper bound on `χ`** (Section III, after Eq. (6), p. 3; corrected constant). For `β > 0`,
Hermitian `H̄`, `δ > 0` and `ε ≥ 0`:
`χ(H̄, δ, ε) ≤ 1/2 − 2ε/(βδ)`, so `χ(H̄, δ, ε) > 0` only if `ε < βδ/4`; together with the bound
`D(ω(β, H₁), ω(β, H₂)) ≤ β‖H₁ − H₂‖/4` for all Hermitian `H₁, H₂` that it rests on.
(The page prints `1/2 − 4ε/(βδ)` and `ε ≤ βδ/8`, which is false.) -/
theorem ub_chi {d : Type} [Fintype d] [DecidableEq d] (β : ℝ) (hβ : 0 < β)
    (Hbar : Matrix d d ℂ) (hHbar : Hbar.IsHermitian) (δ : ℝ) (hδ : 0 < δ) (ε : ℝ) (hε : 0 ≤ ε) :
    chiBall β Hbar δ ε ≤ (((1 / 2 - 2 * ε / (β * δ)) : ℝ) : EReal) ∧
    (0 < chiBall β Hbar δ ε → ε < β * δ / 4) ∧
    (∀ H₁ H₂ : Matrix d d ℂ, H₁.IsHermitian → H₂.IsHermitian →
        buresAngle (gibbs β H₁) (gibbs β H₂) ≤ β * specSeminorm (H₁ - H₂) / 4) := by sorry

end PlanckThermal

-- Prove2me | Theorems.hex_7a.hex_d3.Thm_PlanckThermal_eq_G7
-- name    : PlanckThermal.eq_G7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:13:12.584486+00:00
-- url     : https://prove2.me/theorems/7ad3b228-90d3-570b-8ff1-ded8d42d729b
-- title:
--   Eq. (G.7) — speed-limit form: one of two Hamiltonians is still $\tfrac12D(\omega_1,\omega_2)-\tfrac{t}{4\tau_{\rm Pl}}\beta\|\Delta H\|$ from thermal
-- statement:
--   For every thermalization machine, Hermitian $H^{(1)}_S,H^{(2)}_S$, $\beta>0$ and $t\ge0$, at least one $i\in\{1,2\}$ satisfies
--
--   $$
--   D\big(\rho^{(i)}_S(t),\omega_\beta(H^{(i)}_S)\big)\ge\frac12D\big(\omega_\beta(H^{(1)}_S),\omega_\beta(H^{(2)}_S)\big)-\frac{t}{4\tau_{\rm Pl}}\,\beta\,\|H^{(1)}_S-H^{(2)}_S\|,
--   $$
--
--   where $\rho^{(i)}_S(t)=\rho_S(t,H^{(i)}_S)$ and $\tau_{\rm Pl}=\hbar\beta$. The right-hand side depends only on the system; before a time of order $\tau_{\rm Pl}$ no machine can bring both outputs close to their Gibbs states.
--
--   Differences from the source:
--   - encoding: system $S$ and machine $M$ "of no restricted size" → finite index types of any cardinality for $S$ and for the ancilla $M$; reason: all tools of the paper ((A.8)–(A.13), (B.4)) are stated for density matrices; every finite dimension is allowed
--   - reading: machine Hamiltonians $V_{SM}(t)$, $H_M(t)$ with no stated regularity → a continuous Hermitian control $K(t)=V_{SM}(t)+\mathbb 1\otimes H_M(t)$ on $S\otimes M$; reason: the Schrödinger equation (3) must have a solution; continuity guarantees a unique propagator. Excluded: discontinuous or merely measurable controls and instantaneous kicks
--   - encoding: $U(t)=\mathcal T\exp\big(\tfrac{i}{\hbar}\int_0^t H_{\rm tot}\big)$ (B.2) → $U$ solves $i\hbar\,\partial_tU=H_{\rm tot}(t)U$, $U(0)=\mathbb 1$; reason: the sign in (B.2) is a slip; (3) and (C.2) fix $\dot\rho=-\tfrac{i}{\hbar}[H,\rho]$
--   - encoding: $\tau_{\rm Pl}=\hbar/(k_BT)$ → $\tau_{\rm Pl}=\hbar\beta$ ($k_B$ absorbed into $\beta$); reason: same quantity
--   - encoding: $\lambda_{\max}(A)-\lambda_{\min}(A)$ (A.14) → supremum minus infimum of the Rayleigh quotient $\mathrm{Re}\langle v,Av\rangle$ over unit vectors; reason: for Hermitian $A$ these are its largest and smallest eigenvalues
--   - encoding: fidelity $F(\rho,\sigma)=(\mathrm{Tr}\sqrt{\sqrt\sigma\rho\sqrt\sigma})^2$ (A.1) → the published `WildeQIT.fidelity` $\|\sqrt\rho\sqrt\sigma\|_1^2$; reason: the two expressions agree on positive semidefinite matrices, the only arguments used
-- source:
--   Abiuso, Rolandi, Calsamiglia, Sekatski, Perarnau-Llobet, An information-theoretic proof of the Planckian bound for thermalization, arXiv:2506.19188v1, Eq. (G.7), p. SM 13 (PDF p. 20)

import Mathlib
import Definitions.hex_fa.hex_e7.Def_PlanckThermal_Basic
import Definitions.hex_35.hex_67.Def_PlanckThermal_Machine

open Matrix
open scoped ComplexOrder

namespace PlanckThermal

/-- **Eq. (G.7)** (speed-limit form, p. SM 13). For every thermalization machine, all Hermitian
`H⁽¹⁾, H⁽²⁾` and every `t ≥ 0`, at least one `i ∈ {1, 2}` satisfies
`D(ρ_S(t, H⁽ⁱ⁾), ω(β, H⁽ⁱ⁾)) ≥ ½ D(ω(β, H⁽¹⁾), ω(β, H⁽²⁾)) − (t/(4τ_Pl)) β‖H⁽¹⁾ − H⁽²⁾‖`,
`τ_Pl = ℏβ`, i.e. the subtracted term is `t‖H⁽¹⁾ − H⁽²⁾‖/(4ℏ)`. -/
theorem eq_G7 {d : Type} [Fintype d] [DecidableEq d] (ℏ β : ℝ) (hℏ : 0 < ℏ) (hβ : 0 < β)
    (Mc : Machine d) (H₁ H₂ : Matrix d d ℂ) (h₁ : H₁.IsHermitian) (h₂ : H₂.IsHermitian)
    (t : ℝ) (ht : 0 ≤ t) :
    (1 / 2 * buresAngle (gibbs β H₁) (gibbs β H₂) - t / (4 * (ℏ * β)) * (β * specSeminorm (H₁ - H₂))
        ≤ buresAngle (Mc.outS ℏ H₁ t) (gibbs β H₁)) ∨
    (1 / 2 * buresAngle (gibbs β H₁) (gibbs β H₂) - t / (4 * (ℏ * β)) * (β * specSeminorm (H₁ - H₂))
        ≤ buresAngle (Mc.outS ℏ H₂ t) (gibbs β H₂)) := by sorry

end PlanckThermal

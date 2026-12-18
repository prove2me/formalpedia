-- Prove2me | Theorems.hex_50.hex_a9.Thm_PlanckThermal_eq_D7
-- name    : PlanckThermal.eq_D7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:14:17.950827+00:00
-- url     : https://prove2.me/theorems/50a9f4af-272d-58fa-8ffb-b7f4c4836171
-- title:
--   Eq. (D.7) — full qubit bound: $\tilde\chi^2=\max_\theta[\cos^2\theta\,p(1-p)+\sin^2\theta\,q(p)]$, transversal direction optimal
-- statement:
--   Let $\rho$ be a qubit density matrix with eigenvalues $p,1-p$, $0<p<1$, and $q(p)=(2p-1)^2/(\ln p-\ln(1-p))^2$ (with $q(1/2)=1/4$, its limit). Then
--
--   1. $\displaystyle\tilde\chi^2(\rho)_{\rm Qbit}=\max_\theta\Big[\cos^2\theta\,p(1-p)+\sin^2\theta\,\frac{(2p-1)^2}{(\ln p-\ln(1-p))^2}\Big]$;
--   2. the second addend is always the bigger one, $q(p)\ge p(1-p)$, so $\sin^2\theta=1$ is optimal;
--   3. hence $\tilde\chi(\rho)=|2p-1|/|\ln p-\ln(1-p)|$ (equal to $1/2$ at $p=1/2$).
--
--   Differences from the source:
--   - reading: $\frac{(2p-1)^2}{(\ln p-\ln(1-p))^2}$ at $p=1/2$ ($0/0$) → its limit $1/4$; reason: continuous extension
--   - encoding: $\max_\theta$ → supremum over $\theta\in\mathbb R$; reason: the bracket is continuous and periodic, so the supremum is attained
-- source:
--   Abiuso, Rolandi, Calsamiglia, Sekatski, Perarnau-Llobet, An information-theoretic proof of the Planckian bound for thermalization, arXiv:2506.19188v1, Eq. (D.7), p. SM 8 (PDF p. 15)

import Mathlib
import Definitions.hex_fa.hex_e7.Def_PlanckThermal_Basic
import Definitions.hex_da.hex_09.Def_PlanckThermal_ChiTilde

open Matrix
open scoped ComplexOrder

namespace PlanckThermal

/-- **Eq. (D.7)** (full qubit bound, p. SM 8). Let `ρ` be a qubit density matrix with eigenvalues
`p, 1 − p`, `0 < p < 1`, and write `q(p) = (2p − 1)²/(ln p − ln(1 − p))²` (`q(1/2) = 1/4`, its
limit). Then
(a) `χ̃²(ρ) = max_θ [cos²θ · p(1 − p) + sin²θ · q(p)]`;
(b) the second addend dominates: `q(p) ≥ p(1 − p)`, so `sin²θ = 1` is optimal;
(c) hence `χ̃(ρ) = |2p − 1|/|ln p − ln(1 − p)|` (`= 1/2` at `p = 1/2`). -/
theorem eq_D7 (ρ : Matrix (Fin 2) (Fin 2) ℂ) (hρ : IsDensity ρ) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (hdiag : ρ = U * Matrix.diagonal ![(p : ℂ), ((1 - p : ℝ) : ℂ)] * Uᴴ) :
    let q : ℝ := if p = 1 / 2 then 1 / 4
      else (2 * p - 1) ^ 2 / (Real.log p - Real.log (1 - p)) ^ 2
    chiTildeRho ρ ^ 2 = (⨆ θ : ℝ, Real.cos θ ^ 2 * (p * (1 - p)) + Real.sin θ ^ 2 * q) ∧
    p * (1 - p) ≤ q ∧
    chiTildeRho ρ = (if p = 1 / 2 then 1 / 2
      else |2 * p - 1| / |Real.log p - Real.log (1 - p)|) := by sorry

end PlanckThermal

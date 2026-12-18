-- Prove2me | Theorems.hex_ca.hex_71.Thm_PlanckThermal_eq_D3
-- name    : PlanckThermal.eq_D3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:13:32.554952+00:00
-- url     : https://prove2.me/theorems/ca71fc43-20c3-5b4d-8c4e-7e9b03b00c74
-- title:
--   Eq. (D.3) — QFI of an exponential family in the eigenbasis (corrected: $|X'_{ij}|^2$, limit value at $p_i=p_j$)
-- statement:
--   Let $\theta\mapsto X_\theta$ be Hermitian-valued and differentiable at $\theta$, $\rho_\theta=e^{-X_\theta}/\mathrm{Tr}\,e^{-X_\theta}$ (D.1), and $\rho_\theta=\sum_ip_i|\psi_i\rangle\langle\psi_i|$ any eigen-decomposition. With $X'_{ij}=\langle\psi_i|\partial_\theta X_\theta|\psi_j\rangle$,
--
--   $$
--   F_\theta=\sum_{i,j}L(p_i,p_j)\,|X'_{ij}|^2-\Big(\sum_ip_iX'_{ii}\Big)^2,\qquad L(p,q)=\frac{2(p-q)^2}{(\ln p-\ln q)^2(p+q)},\quad L(p,p)=p.
--   $$
--
--   This closed form of the thermal QFI is the starting point of all lower bounds on $\tilde\chi$ in Appendix D.
--
--   Differences from the source:
--   - correction: $\sum_{ij}\frac{2(p_i-p_j)^2}{(\ln p_i-\ln p_j)^2(p_i+p_j)}X'_{ij}$, a $0/0$ term at $p_i=p_j$ → $\sum_{ij}L(p_i,p_j)|X'_{ij}|^2$ with $L(p,p)=p$; reason: notation repair: the QFI is quadratic in the perturbation and with $X'_{ij}$ the sum is not even real; the display after (D.3) defining $\tilde\chi(\rho)$ uses $|X'_{ij}|^2$, and $L(p,p)=p$ is the limit of $L(p,q)$ as $q\to p$, which also reproduces the classical variance $\sum_ip_iX'^2_{ii}-(\sum_ip_iX'_{ii})^2$ of the diagonal part
--   - encoding: derivative $\partial_\theta X_\theta$ → entrywise derivative, entrywise differentiability at $\theta$; reason: same object for matrices
--   - encoding: $F(\rho_\theta)=\mathrm{Tr}[\partial_\theta\rho_\theta J^{-1}_{\rho_\theta}[\partial_\theta\rho_\theta]]$ (A.13) → $\sum_{ij}2|(\partial_\theta\rho_\theta)_{ij}|^2/(p_i+p_j)$ in an eigenbasis, terms with $p_i+p_j=0$ omitted, entrywise derivative; reason: this is (A.12)–(A.13) with $J^{-1}_\rho$ acting on the support of $\rho$
-- source:
--   Abiuso, Rolandi, Calsamiglia, Sekatski, Perarnau-Llobet, An information-theoretic proof of the Planckian bound for thermalization, arXiv:2506.19188v1, Eq. (D.3), p. SM 7 (PDF p. 14)

import Mathlib
import Definitions.hex_fa.hex_e7.Def_PlanckThermal_Basic
import Definitions.hex_bc.hex_19.Def_PlanckThermal_QFI
import Definitions.hex_da.hex_09.Def_PlanckThermal_ChiTilde

open Matrix
open scoped ComplexOrder

namespace PlanckThermal

/-- **Eq. (D.3)** (QFI of an exponential family, p. SM 7; corrected notation). Let `θ ↦ X_θ` be
Hermitian-valued and differentiable at `θ`, `ρ_θ = e^{−X_θ}/Tr e^{−X_θ}`, and
`ρ_θ = Σᵢ pᵢ |ψᵢ⟩⟨ψᵢ|` any eigen-decomposition (`U` unitary with columns `ψᵢ`). With
`X'ᵢⱼ = ⟨ψᵢ|∂_θX_θ|ψⱼ⟩`,
`F_θ = Σᵢⱼ L(pᵢ, pⱼ) |X'ᵢⱼ|² − (Σᵢ pᵢ X'ᵢᵢ)²`,
`L(p, q) = 2(p − q)²/((ln p − ln q)²(p + q))` for `p ≠ q` and `L(p, p) = p`. -/
theorem eq_D3 {d : Type} [Fintype d] [DecidableEq d] (X : ℝ → Matrix d d ℂ) (θ : ℝ)
    (hX : ∀ x, (X x).IsHermitian) (hdiff : ∀ i j, DifferentiableAt ℝ (fun x => X x i j) θ)
    (U : Matrix d d ℂ) (hU : U ∈ Matrix.unitaryGroup d ℂ) (p : d → ℝ)
    (hdiag : gibbs 1 (X θ) = U * Matrix.diagonal (fun i => (p i : ℂ)) * Uᴴ) :
    qfi (fun x => gibbs 1 (X x)) θ =
      ∑ i, ∑ j, Lfun (p i) (p j) * ‖(Uᴴ * matDeriv X θ * U) i j‖ ^ 2 -
        (∑ i, p i * ((Uᴴ * matDeriv X θ * U) i i).re) ^ 2 := by sorry

end PlanckThermal

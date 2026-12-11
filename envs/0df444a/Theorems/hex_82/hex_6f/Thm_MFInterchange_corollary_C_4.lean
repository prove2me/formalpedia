-- Prove2me | Theorems.hex_82.hex_6f.Thm_MFInterchange_corollary_C_4
-- name    : MFInterchange.corollary_C_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:06:42.577339+00:00
-- url     : https://prove2.me/theorems/826f2db1-eee2-5431-be8b-995dc33a8985
-- title:
--   Corollary C.4 — $\pi_\beta(\lambda)/\pi_\beta(\eta)\le e^{\beta(d-1)}(n+1)^d(n+d)^{d(d-1)}e^{n(F_\beta(x_\lambda)-F_\beta(x_\eta))}$
-- statement:
--   Setting (Section 2, p. 8): integers $n\ge 2$, $d\ge 2$, $\mathcal H=(\mathbb C^d)^{\otimes n}$ (operators are complex matrices indexed by words $[n]\to[d]$), $T_{ij}$ the swap of factors $i,j$, $H=-\frac1n\sum_{i<j}T_{ij}$, Gibbs state $\rho=e^{-\beta H}/\mathrm{Tr}\,e^{-\beta H}$, KMS inner product $\langle X,Y\rangle_\rho=\mathrm{Tr}(\rho^{1/2}X^\dagger\rho^{1/2}Y)$. $\lambda_1,\dots,\lambda_{d^2-1}$ are traceless Hermitian $d\times d$ matrices with $\mathrm{Tr}(\lambda_\alpha\lambda_\beta)=2\delta_{\alpha\beta}$ (2.22); $J^\alpha_i=(2d)^{-1/2}\lambda_\alpha^{(i)}$; $\mathcal L_{\rm loc}$ is the Davies generator (Definition 2.5, Heisenberg picture) of $H$ with the jumps $\{J^\alpha_i\}$ and the Metropolis weight $\gamma(\omega)=\min\{1,e^{-\beta\omega}\}$; Bohr components use the energy eigenprojections of $H$. $\Omega_{n,d}$ is the set of Young diagrams with $n$ boxes and at most $d$ rows, $\Pi_\lambda$ the projector onto $V^\lambda\otimes W^\lambda$. $\mathrm{gap}(\mathcal L)$ is the smallest non-zero eigenvalue of $-\mathcal L$.
--
--   For $n\ge2$, $d\ge2$, $\beta>0$ and $\lambda,\eta\in\Omega_{n,d}$: $\pi_\beta(\lambda)\le e^{\beta(d-1)}(n+1)^d(n+d)^{d(d-1)}e^{n(F_\beta(x_\lambda)-F_\beta(x_\eta))}\,\pi_\beta(\eta)$, with $\pi_\beta(\lambda)=\mathrm{Tr}(\rho\Pi_\lambda)$.
--
--   Differences from the source:
--   - encoding: Π_λ the orthogonal projector onto V^λ ⊗ W^λ; dim V^λ, dim W^λ → Π_λ = QAlgorithms.Schur.isotypicProjector λ (the λ-isotypic central idempotent of the S_n tensor action), dim W^λ = finrank of the published Specht module, dim V^λ = finrank of the published Schur module (image of the Young symmetrizer); reason: by Schur–Weyl duality (Theorem 2.1) these are the paper's objects; no instance changes
--   - encoding: the ratio π_β(λ)/π_β(η) ≤ … → π_β(λ) ≤ … · π_β(η); reason: π_β(η) > 0 (every Schur–Weyl block is nonzero), so the two forms are equivalent
-- source:
--   Escobar, Lin, Ragone, Stubbs, On the Metastability of the Mean-Field Interchange Model for Local Dimension ≥3, arXiv:2610.01987v2, Corollary C.4, p. 27

import Mathlib
import Definitions.hex_db.hex_94.Def_MFInterchange_FreeEnergy

open Matrix Filter Topology

namespace MFInterchange

/-- **Corollary C.4** (arXiv:2610.01987v2, p. 27). For `λ, η ∈ Ω_{n,d}`,
`π_β(λ)/π_β(η) ≤ e^{β(d−1)} (n+1)^d (n+d)^{d(d−1)} e^{n(F_β(x_λ) − F_β(x_η))}`
(stated multiplied out by `π_β(η)`). -/
theorem corollary_C_4 (d n : ℕ) (hd : 2 ≤ d) (hn : 2 ≤ n) (β : ℝ) (hβ : 0 < β)
    (lam η : Omega d n) :
    piβ β lam ≤ Real.exp (β * ((d : ℝ) - 1)) * ((n : ℝ) + 1) ^ d * ((n : ℝ) + d) ^ (d * (d - 1)) *
      Real.exp (n * (Fβ β (xOf lam) - Fβ β (xOf η))) * piβ β η := by sorry

end MFInterchange

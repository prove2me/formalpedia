-- Prove2me | Theorems.hex_7d.hex_8c.Thm_MFInterchange_proposition_2_2
-- name    : MFInterchange.proposition_2_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:05:47.878491+00:00
-- url     : https://prove2.me/theorems/7d8ccd80-bab4-5cc0-8ff0-2c5c8d58ee8a
-- title:
--   Proposition 2.2 — $Q$ and $P$ commute, $H$ commutes with both, $H=\sum_\lambda E_\lambda\Pi_\lambda$ with $E_\lambda=-\frac1n\sum_{b\in\lambda}c(b)$
-- statement:
--   Setting (Section 2, p. 8): integers $n\ge 2$, $d\ge 2$, $\mathcal H=(\mathbb C^d)^{\otimes n}$ (operators are complex matrices indexed by words $[n]\to[d]$), $T_{ij}$ the swap of factors $i,j$, $H=-\frac1n\sum_{i<j}T_{ij}$, Gibbs state $\rho=e^{-\beta H}/\mathrm{Tr}\,e^{-\beta H}$, KMS inner product $\langle X,Y\rangle_\rho=\mathrm{Tr}(\rho^{1/2}X^\dagger\rho^{1/2}Y)$. $\lambda_1,\dots,\lambda_{d^2-1}$ are traceless Hermitian $d\times d$ matrices with $\mathrm{Tr}(\lambda_\alpha\lambda_\beta)=2\delta_{\alpha\beta}$ (2.22); $J^\alpha_i=(2d)^{-1/2}\lambda_\alpha^{(i)}$; $\mathcal L_{\rm loc}$ is the Davies generator (Definition 2.5, Heisenberg picture) of $H$ with the jumps $\{J^\alpha_i\}$ and the Metropolis weight $\gamma(\omega)=\min\{1,e^{-\beta\omega}\}$; Bohr components use the energy eigenprojections of $H$. $\Omega_{n,d}$ is the set of Young diagrams with $n$ boxes and at most $d$ rows, $\Pi_\lambda$ the projector onto $V^\lambda\otimes W^\lambda$. $\mathrm{gap}(\mathcal L)$ is the smallest non-zero eigenvalue of $-\mathcal L$.
--
--   For $n\ge2$, $d\ge2$: (a) $Q(U)P(\sigma)=P(\sigma)Q(U)$ for every $U\in SU(d)$ and $\sigma\in S_n$, where $Q(U)=U^{\otimes n}$ and $P(\sigma)|i_1\dots i_n\rangle=|i_{\sigma^{-1}(1)}\dots i_{\sigma^{-1}(n)}\rangle$; (b) $HQ(U)=Q(U)H$ and $HP(\sigma)=P(\sigma)H$; (c) $H=\sum_{\lambda\in\Omega_{n,d}}E_\lambda\Pi_\lambda$ with $E_\lambda=\frac1{2n}(-\sum_i\lambda_i^2+\sum_i(2i-1)\lambda_i)$; (d) $E_\lambda=-\frac1n\sum_{b\in\lambda}c(b)$, where $c(b)=j-i$ is the content of the box $b$ in row $i$ and column $j$.
--
--   Differences from the source:
--   - encoding: Π_λ the orthogonal projector onto V^λ ⊗ W^λ; dim V^λ, dim W^λ → Π_λ = QAlgorithms.Schur.isotypicProjector λ (the λ-isotypic central idempotent of the S_n tensor action), dim W^λ = finrank of the published Specht module, dim V^λ = finrank of the published Schur module (image of the Young symmetrizer); reason: by Schur–Weyl duality (Theorem 2.1) these are the paper's objects; no instance changes
-- source:
--   Escobar, Lin, Ragone, Stubbs, On the Metastability of the Mean-Field Interchange Model for Local Dimension ≥3, arXiv:2610.01987v2, Proposition 2.2, p. 9

import Mathlib
import Definitions.hex_db.hex_94.Def_MFInterchange_FreeEnergy

open Matrix Filter Topology

namespace MFInterchange

/-- **Proposition 2.2** (arXiv:2610.01987v2, p. 9). `Q` and `P` commute, `H` commutes with both,
`H = ∑_λ E_λ Π_λ`, and `E_λ = −(1/n) ∑_{b ∈ λ} c(b)`. -/
theorem proposition_2_2 (d n : ℕ) (hd : 2 ≤ d) (hn : 2 ≤ n) :
    (∀ (U : Matrix.specialUnitaryGroup (Fin d) ℂ) (σ : Equiv.Perm (Fin n)),
      Q n U * P d σ = P d σ * Q n U) ∧
    (∀ U : Matrix.specialUnitaryGroup (Fin d) ℂ, Ham d n * Q n U = Q n U * Ham d n) ∧
    (∀ σ : Equiv.Perm (Fin n), Ham d n * P d σ = P d σ * Ham d n) ∧
    Ham d n = ∑ lam : Omega d n, (energy lam : ℂ) • Pi lam ∧
    ∀ lam : Omega d n, energy lam = -(1 / (n : ℝ)) * (contentSum lam : ℝ) := by sorry

end MFInterchange

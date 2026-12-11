-- Prove2me | Theorems.hex_72.hex_1d.Thm_MFInterchange_lemma_C_3
-- name    : MFInterchange.lemma_C_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:06:42.152814+00:00
-- url     : https://prove2.me/theorems/721d3d05-3174-54f7-96e6-26fba2795063
-- title:
--   Lemma C.3 — $\pi_\beta(\lambda)=\frac{\Theta(1)}{Z_\beta}n^{-\frac{r-1}2}\prod_{i\le r}x_{\lambda,i}^{-1/2}e^{-\frac\beta2\sum(2i-1)x_{\lambda,i}}\frac{p_1}{p_2}e^{nF_\beta(x_\lambda)}$
-- statement:
--   Setting (Section 2, p. 8): integers $n\ge 2$, $d\ge 2$, $\mathcal H=(\mathbb C^d)^{\otimes n}$ (operators are complex matrices indexed by words $[n]\to[d]$), $T_{ij}$ the swap of factors $i,j$, $H=-\frac1n\sum_{i<j}T_{ij}$, Gibbs state $\rho=e^{-\beta H}/\mathrm{Tr}\,e^{-\beta H}$, KMS inner product $\langle X,Y\rangle_\rho=\mathrm{Tr}(\rho^{1/2}X^\dagger\rho^{1/2}Y)$. $\lambda_1,\dots,\lambda_{d^2-1}$ are traceless Hermitian $d\times d$ matrices with $\mathrm{Tr}(\lambda_\alpha\lambda_\beta)=2\delta_{\alpha\beta}$ (2.22); $J^\alpha_i=(2d)^{-1/2}\lambda_\alpha^{(i)}$; $\mathcal L_{\rm loc}$ is the Davies generator (Definition 2.5, Heisenberg picture) of $H$ with the jumps $\{J^\alpha_i\}$ and the Metropolis weight $\gamma(\omega)=\min\{1,e^{-\beta\omega}\}$; Bohr components use the energy eigenprojections of $H$. $\Omega_{n,d}$ is the set of Young diagrams with $n$ boxes and at most $d$ rows, $\Pi_\lambda$ the projector onto $V^\lambda\otimes W^\lambda$. $\mathrm{gap}(\mathcal L)$ is the smallest non-zero eigenvalue of $-\mathcal L$.
--
--   For every $d\ge2$ there are constants $0<c\le C$ such that for all $n\ge2$, $\beta>0$ and $\lambda\in\Omega_{n,d}$: $c\,R_\beta(\lambda)\le\pi_\beta(\lambda)\le C\,R_\beta(\lambda)$, where $\pi_\beta(\lambda)=\mathrm{Tr}(\rho\Pi_\lambda)$, $r=\ell(\lambda)$ is the number of non-empty rows, $x_\lambda=\lambda/n$, $Z_\beta=\mathrm{Tr}\,e^{-\beta H}$, $F_\beta(x)=\frac\beta2\sum_ix_i^2-\sum_ix_i\log x_i$, $p_1/p_2$ is the rational factor of (C.4), and $R_\beta(\lambda)=\frac1{Z_\beta}n^{-(r-1)/2}\prod_{i\le r}x_{\lambda,i}^{-1/2}e^{-(\beta/2)\sum_i(2i-1)x_{\lambda,i}}\frac{p_1(\lambda;d)}{p_2(\lambda;d)}e^{nF_\beta(x_\lambda)}$.
--
--   Differences from the source:
--   - encoding: Π_λ the orthogonal projector onto V^λ ⊗ W^λ; dim V^λ, dim W^λ → Π_λ = QAlgorithms.Schur.isotypicProjector λ (the λ-isotypic central idempotent of the S_n tensor action), dim W^λ = finrank of the published Specht module, dim V^λ = finrank of the published Schur module (image of the Young symmetrizer); reason: by Schur–Weyl duality (Theorem 2.1) these are the paper's objects; no instance changes
--   - reading: Θ(1) → two-sided bounds c ≤ π_β(λ)/R_β(λ) ≤ C with 0 < c ≤ C depending only on d, uniform in n ≥ 2, β > 0 and λ; reason: the Θ(1) comes only from Stirling's formula applied to r ≤ d factorials ((C.26)–(C.31)), so it is independent of n, λ and β
-- source:
--   Escobar, Lin, Ragone, Stubbs, On the Metastability of the Mean-Field Interchange Model for Local Dimension ≥3, arXiv:2610.01987v2, Lemma C.3, p. 26

import Mathlib
import Definitions.hex_db.hex_94.Def_MFInterchange_FreeEnergy

open Matrix Filter Topology

namespace MFInterchange

/-- **Lemma C.3** (arXiv:2610.01987v2, p. 26). With `x_λ = λ/n` and `r = ℓ(λ)`,
`π_β(λ) = (Θ(1)/Z_β) n^{−(r−1)/2} ∏_{i ≤ r} x_{λ,i}^{−1/2} e^{−(β/2)∑_i (2i−1)x_{λ,i}}
(p_1(λ;d)/p_2(λ;d)) e^{nF_β(x_λ)}`, the `Θ(1)` bounded above and below by constants depending
only on `d`. -/
theorem lemma_C_3 (d : ℕ) (hd : 2 ≤ d) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ n : ℕ, 2 ≤ n → ∀ β : ℝ, 0 < β → ∀ lam : Omega d n,
      c * ((1 / Zβ d n β) * (n : ℝ) ^ (-((numRows lam : ℝ) - 1) / 2) *
          (∏ i ∈ Finset.univ.filter (fun i : Fin d => rows lam i ≠ 0), xOf lam i ^ (-(1 / 2 : ℝ))) *
          Real.exp (-(β / 2) * ∑ i : Fin d, (2 * ((i : ℕ) : ℝ) + 1) * xOf lam i) *
          p1p2 lam * Real.exp (n * Fβ β (xOf lam))) ≤ piβ β lam ∧
      piβ β lam ≤
        C * ((1 / Zβ d n β) * (n : ℝ) ^ (-((numRows lam : ℝ) - 1) / 2) *
          (∏ i ∈ Finset.univ.filter (fun i : Fin d => rows lam i ≠ 0), xOf lam i ^ (-(1 / 2 : ℝ))) *
          Real.exp (-(β / 2) * ∑ i : Fin d, (2 * ((i : ℕ) : ℝ) + 1) * xOf lam i) *
          p1p2 lam * Real.exp (n * Fβ β (xOf lam))) := by sorry

end MFInterchange

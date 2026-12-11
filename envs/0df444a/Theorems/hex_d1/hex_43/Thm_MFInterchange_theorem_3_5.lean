-- Prove2me | Theorems.hex_d1.hex_43.Thm_MFInterchange_theorem_3_5
-- name    : MFInterchange.theorem_3_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:06:41.009591+00:00
-- url     : https://prove2.me/theorems/d14379e3-8c66-5494-8775-d0519a2d485e
-- title:
--   Theorem 3.5 — one-box-move rates $L_{\lambda\to\mu}=\gamma(E_\mu-E_\lambda)\frac nd\frac{\dim V^\mu}{\dim V^\nu}\frac{\dim W^\nu}{\dim W^\lambda}$
-- statement:
--   Setting (Section 2, p. 8): integers $n\ge 2$, $d\ge 2$, $\mathcal H=(\mathbb C^d)^{\otimes n}$ (operators are complex matrices indexed by words $[n]\to[d]$), $T_{ij}$ the swap of factors $i,j$, $H=-\frac1n\sum_{i<j}T_{ij}$, Gibbs state $\rho=e^{-\beta H}/\mathrm{Tr}\,e^{-\beta H}$, KMS inner product $\langle X,Y\rangle_\rho=\mathrm{Tr}(\rho^{1/2}X^\dagger\rho^{1/2}Y)$. $\lambda_1,\dots,\lambda_{d^2-1}$ are traceless Hermitian $d\times d$ matrices with $\mathrm{Tr}(\lambda_\alpha\lambda_\beta)=2\delta_{\alpha\beta}$ (2.22); $J^\alpha_i=(2d)^{-1/2}\lambda_\alpha^{(i)}$; $\mathcal L_{\rm loc}$ is the Davies generator (Definition 2.5, Heisenberg picture) of $H$ with the jumps $\{J^\alpha_i\}$ and the Metropolis weight $\gamma(\omega)=\min\{1,e^{-\beta\omega}\}$; Bohr components use the energy eigenprojections of $H$. $\Omega_{n,d}$ is the set of Young diagrams with $n$ boxes and at most $d$ rows, $\Pi_\lambda$ the projector onto $V^\lambda\otimes W^\lambda$. $\mathrm{gap}(\mathcal L)$ is the smallest non-zero eigenvalue of $-\mathcal L$.
--
--   For $n\ge2$, $d\ge2$, every Gell-Mann family and every weight $\gamma:\mathbb R\to\mathbb R$, with $L_{\lambda\to\mu}=\mathrm{Tr}(\Pi_\lambda\mathcal L^\gamma_{\rm loc}(\Pi_\mu))/\mathrm{Tr}(\Pi_\lambda)$: (0) for distinct $\lambda,\mu$ there is at most one $\nu\in\lambda^-\cap\mu^-$; (1) if $\lambda\ne\mu$ and $\nu\in\lambda^-\cap\mu^-$ then $L_{\lambda\to\mu}=\gamma(E_\mu-E_\lambda)\frac nd\frac{\dim V^\mu}{\dim V^\nu}\frac{\dim W^\nu}{\dim W^\lambda}$; (2) if $\lambda\ne\mu$ and $\lambda\not\sim\mu$ then $L_{\lambda\to\mu}=0$; (3) $L_{\lambda\to\lambda}=-\sum_{\eta\ne\lambda}L_{\lambda\to\eta}$.
--
--   Differences from the source:
--   - encoding: the Gell-Mann matrices: traceless Hermitian generators with Tr(λ_αλ_β) = 2δ_αβ, (2.22) → any family `G : GellMann d` with exactly these properties; the statement holds for every such family; reason: (2.22) is the only property the paper requires of the λ_α; any two such families are related by a real orthogonal change of basis
--   - encoding: Π_λ the orthogonal projector onto V^λ ⊗ W^λ; dim V^λ, dim W^λ → Π_λ = QAlgorithms.Schur.isotypicProjector λ (the λ-isotypic central idempotent of the S_n tensor action), dim W^λ = finrank of the published Specht module, dim V^λ = finrank of the published Schur module (image of the Young symmetrizer); reason: by Schur–Weyl duality (Theorem 2.1) these are the paper's objects; no instance changes
--   - generalization: Metropolis weight γ_M (the paper's standing choice; γ in (3.20)) → an arbitrary real weight γ; reason: the derivation (B.41)–(B.44) does not use the form of γ; γ = γ_M gives the source statement
--   - encoding: λ⁻ ∩ μ⁻ by box removal → Young diagram inclusion; reason: equivalent for diagrams whose sizes differ by one
-- source:
--   Escobar, Lin, Ragone, Stubbs, On the Metastability of the Mean-Field Interchange Model for Local Dimension ≥3, arXiv:2610.01987v2, Theorem 3.5, p. 15

import Mathlib
import Definitions.hex_db.hex_94.Def_MFInterchange_FreeEnergy

open Matrix Filter Topology

namespace MFInterchange

/-- **Theorem 3.5** (arXiv:2610.01987v2, p. 15). The Young diagram generator has entries
`L_{λ→μ} = γ(E_μ − E_λ) (n/d) (dim V^μ / dim V^ν) (dim W^ν / dim W^λ)` if `λ ∼^ν μ`, `λ ≠ μ` (and
`ν ∈ λ⁻ ∩ μ⁻` is then unique), `L_{λ→λ} = −∑_{η ≠ λ} L_{λ→η}`, and `0` otherwise (any weight `γ`). -/
theorem theorem_3_5 (d n : ℕ) (hd : 2 ≤ d) (hn : 2 ≤ n) (G : GellMann d) (γ : ℝ → ℝ) :
    (∀ (lam μ : Omega d n) (ν ν' : Omega d (n - 1)), lam ≠ μ → IsRemoval ν lam → IsRemoval ν μ →
      IsRemoval ν' lam → IsRemoval ν' μ → ν = ν') ∧
    (∀ (lam μ : Omega d n) (ν : Omega d (n - 1)), lam ≠ μ → IsRemoval ν lam → IsRemoval ν μ →
      chainW G γ n lam μ = ((γ (energy μ - energy lam) * ((n : ℝ) / d) *
        ((dimV μ : ℝ) / (dimV ν : ℝ)) * ((dimW ν : ℝ) / (dimW lam : ℝ)) : ℝ) : ℂ)) ∧
    (∀ lam μ : Omega d n, lam ≠ μ → ¬ Adj lam μ → chainW G γ n lam μ = 0) ∧
    ∀ lam : Omega d n,
      chainW G γ n lam lam = -∑ η ∈ Finset.univ.erase lam, chainW G γ n lam η := by sorry

end MFInterchange

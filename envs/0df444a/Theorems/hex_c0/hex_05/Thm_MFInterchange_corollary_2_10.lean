-- Prove2me | Theorems.hex_c0.hex_05.Thm_MFInterchange_corollary_2_10
-- name    : MFInterchange.corollary_2_10
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:05:56.847197+00:00
-- url     : https://prove2.me/theorems/c005cfce-f29a-5fc0-adf8-d5eaa8d17465
-- title:
--   Corollary 2.10 — $\mathcal L_{\rm loc}$ is equivariant under conjugation by $SU(d)\times S_n$
-- statement:
--   Setting (Section 2, p. 8): integers $n\ge 2$, $d\ge 2$, $\mathcal H=(\mathbb C^d)^{\otimes n}$ (operators are complex matrices indexed by words $[n]\to[d]$), $T_{ij}$ the swap of factors $i,j$, $H=-\frac1n\sum_{i<j}T_{ij}$, Gibbs state $\rho=e^{-\beta H}/\mathrm{Tr}\,e^{-\beta H}$, KMS inner product $\langle X,Y\rangle_\rho=\mathrm{Tr}(\rho^{1/2}X^\dagger\rho^{1/2}Y)$. $\lambda_1,\dots,\lambda_{d^2-1}$ are traceless Hermitian $d\times d$ matrices with $\mathrm{Tr}(\lambda_\alpha\lambda_\beta)=2\delta_{\alpha\beta}$ (2.22); $J^\alpha_i=(2d)^{-1/2}\lambda_\alpha^{(i)}$; $\mathcal L_{\rm loc}$ is the Davies generator (Definition 2.5, Heisenberg picture) of $H$ with the jumps $\{J^\alpha_i\}$ and the Metropolis weight $\gamma(\omega)=\min\{1,e^{-\beta\omega}\}$; Bohr components use the energy eigenprojections of $H$. $\Omega_{n,d}$ is the set of Young diagrams with $n$ boxes and at most $d$ rows, $\Pi_\lambda$ the projector onto $V^\lambda\otimes W^\lambda$. $\mathrm{gap}(\mathcal L)$ is the smallest non-zero eigenvalue of $-\mathcal L$.
--
--   For $n\ge2$, $d\ge2$, every Gell-Mann family, every weight $\gamma:\mathbb R\to\mathbb R$, $U\in SU(d)$, $\sigma\in S_n$ and $X$: with $\mathcal L^\gamma_{\rm loc}$ the Davies generator of $H$ with the jumps $J^\alpha_i$ ($\alpha=1,\dots,d^2-1$) and weight $\gamma$, $\mathcal L^\gamma_{\rm loc}(Q(U)P(\sigma)XP(\sigma)^\dagger Q(U)^\dagger)=Q(U)P(\sigma)\mathcal L^\gamma_{\rm loc}(X)P(\sigma)^\dagger Q(U)^\dagger$. The paper's $\mathcal L_{\rm loc}$ is the case $\gamma=\gamma_M$.
--
--   Differences from the source:
--   - encoding: the Gell-Mann matrices: traceless Hermitian generators with Tr(λ_αλ_β) = 2δ_αβ, (2.22) → any family `G : GellMann d` with exactly these properties; the statement holds for every such family; reason: (2.22) is the only property the paper requires of the λ_α; any two such families are related by a real orthogonal change of basis
--   - generalization: L_loc with the Metropolis weight → the Davies generator of the same jumps for an arbitrary real weight γ; reason: the proof (via (2.21)) does not use γ; γ = γ_M gives the source statement
-- source:
--   Escobar, Lin, Ragone, Stubbs, On the Metastability of the Mean-Field Interchange Model for Local Dimension ≥3, arXiv:2610.01987v2, Corollary 2.10, p. 12

import Mathlib
import Definitions.hex_db.hex_94.Def_MFInterchange_FreeEnergy

open Matrix Filter Topology

namespace MFInterchange

/-- **Corollary 2.10** (arXiv:2610.01987v2, p. 12). The local Davies generator is equivariant under
conjugation by `SU(d) × S_n` (stated for every weight `γ`). -/
theorem corollary_2_10 (d n : ℕ) (hd : 2 ≤ d) (hn : 2 ≤ n) (G : GellMann d) (γ : ℝ → ℝ)
    (U : Matrix.specialUnitaryGroup (Fin d) ℂ) (σ : Equiv.Perm (Fin n)) (X : Op d n) :
    LlocW G γ n (conjQP U σ X) = conjQP U σ (LlocW G γ n X) := by sorry

end MFInterchange

-- Prove2me | Theorems.hex_9d.hex_ce.Thm_MFInterchange_lemma_2_4
-- name    : MFInterchange.lemma_2_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:06:08.52358+00:00
-- url     : https://prove2.me/theorems/9dcecff3-cd5f-55d9-a9f6-50c8f4096153
-- title:
--   Lemma 2.4 — $\mathrm{comm}(SU(d)\times S_n)=\mathrm{span}\{\Pi_\lambda:\lambda\in\Omega_{n,d}\}$
-- statement:
--   Setting (Section 2, p. 8): integers $n\ge 2$, $d\ge 2$, $\mathcal H=(\mathbb C^d)^{\otimes n}$ (operators are complex matrices indexed by words $[n]\to[d]$), $T_{ij}$ the swap of factors $i,j$, $H=-\frac1n\sum_{i<j}T_{ij}$, Gibbs state $\rho=e^{-\beta H}/\mathrm{Tr}\,e^{-\beta H}$, KMS inner product $\langle X,Y\rangle_\rho=\mathrm{Tr}(\rho^{1/2}X^\dagger\rho^{1/2}Y)$. $\lambda_1,\dots,\lambda_{d^2-1}$ are traceless Hermitian $d\times d$ matrices with $\mathrm{Tr}(\lambda_\alpha\lambda_\beta)=2\delta_{\alpha\beta}$ (2.22); $J^\alpha_i=(2d)^{-1/2}\lambda_\alpha^{(i)}$; $\mathcal L_{\rm loc}$ is the Davies generator (Definition 2.5, Heisenberg picture) of $H$ with the jumps $\{J^\alpha_i\}$ and the Metropolis weight $\gamma(\omega)=\min\{1,e^{-\beta\omega}\}$; Bohr components use the energy eigenprojections of $H$. $\Omega_{n,d}$ is the set of Young diagrams with $n$ boxes and at most $d$ rows, $\Pi_\lambda$ the projector onto $V^\lambda\otimes W^\lambda$. $\mathrm{gap}(\mathcal L)$ is the smallest non-zero eigenvalue of $-\mathcal L$.
--
--   For $n\ge2$, $d\ge2$, the joint commutant $\{X\in B(\mathcal H): X\,Q(U)P(\sigma)=Q(U)P(\sigma)\,X\ \forall U\in SU(d),\sigma\in S_n\}$ equals the complex linear span of the Schur–Weyl projectors $\{\Pi_\lambda:\lambda\in\Omega_{n,d}\}$ (both inclusions).
--
--   Differences from the source:
--   - encoding: Π_λ the orthogonal projector onto V^λ ⊗ W^λ; dim V^λ, dim W^λ → Π_λ = QAlgorithms.Schur.isotypicProjector λ (the λ-isotypic central idempotent of the S_n tensor action), dim W^λ = finrank of the published Specht module, dim V^λ = finrank of the published Schur module (image of the Young symmetrizer); reason: by Schur–Weyl duality (Theorem 2.1) these are the paper's objects; no instance changes
-- source:
--   Escobar, Lin, Ragone, Stubbs, On the Metastability of the Mean-Field Interchange Model for Local Dimension ≥3, arXiv:2610.01987v2, Lemma 2.4, p. 9

import Mathlib
import Definitions.hex_db.hex_94.Def_MFInterchange_FreeEnergy

open Matrix Filter Topology

namespace MFInterchange

/-- **Lemma 2.4** (arXiv:2610.01987v2, p. 9). The joint commutant of the `SU(d)` and `S_n` actions
is `span{Π_λ : λ ∈ Ω_{n,d}}`. -/
theorem lemma_2_4 (d n : ℕ) (hd : 2 ≤ d) (hn : 2 ≤ n) :
    commJoint d n = Submodule.span ℂ (Set.range (Pi (d := d) (n := n))) := by sorry

end MFInterchange

-- Prove2me | Theorems.hex_89.hex_1e.Thm_MFInterchange_lemma_F_1
-- name    : MFInterchange.lemma_F_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:06:37.803749+00:00
-- url     : https://prove2.me/theorems/891ebde8-18ed-5405-bb2b-cff69b2dbaf0
-- title:
--   Lemma F.1 — $\ker\mathcal L_{SU(d)}=\mathrm{comm}(SU(d))$, $-\mathcal L_{SU(d)}\ge1$ on $\mathrm{comm}(SU(d))^{\perp\rho}$, $\mathrm{gap}(\mathcal L_{SU(d)})=1$
-- statement:
--   Setting (Section 2, p. 8): integers $n\ge 2$, $d\ge 2$, $\mathcal H=(\mathbb C^d)^{\otimes n}$ (operators are complex matrices indexed by words $[n]\to[d]$), $T_{ij}$ the swap of factors $i,j$, $H=-\frac1n\sum_{i<j}T_{ij}$, Gibbs state $\rho=e^{-\beta H}/\mathrm{Tr}\,e^{-\beta H}$, KMS inner product $\langle X,Y\rangle_\rho=\mathrm{Tr}(\rho^{1/2}X^\dagger\rho^{1/2}Y)$. $\lambda_1,\dots,\lambda_{d^2-1}$ are traceless Hermitian $d\times d$ matrices with $\mathrm{Tr}(\lambda_\alpha\lambda_\beta)=2\delta_{\alpha\beta}$ (2.22); $J^\alpha_i=(2d)^{-1/2}\lambda_\alpha^{(i)}$; $\mathcal L_{\rm loc}$ is the Davies generator (Definition 2.5, Heisenberg picture) of $H$ with the jumps $\{J^\alpha_i\}$ and the Metropolis weight $\gamma(\omega)=\min\{1,e^{-\beta\omega}\}$; Bohr components use the energy eigenprojections of $H$. $\Omega_{n,d}$ is the set of Young diagrams with $n$ boxes and at most $d$ rows, $\Pi_\lambda$ the projector onto $V^\lambda\otimes W^\lambda$. $\mathrm{gap}(\mathcal L)$ is the smallest non-zero eigenvalue of $-\mathcal L$.
--
--   For $n\ge2$, $d\ge2$, $\beta>0$, every Gell-Mann family, with $\Lambda^{\rm tot}_\alpha=\sum_{u=1}^n\lambda_\alpha^{(u)}$ and $\mathcal L_{SU(d)}$ the Davies generator of $H$ with the jumps $\Lambda^{\rm tot}_\alpha/\sqrt{2d}$ ($\alpha=1,\dots,d^2-1$) and the Metropolis weight (F.2): (a) $\ker\mathcal L_{SU(d)}=\mathrm{comm}(SU(d))$; (b) $\mathrm{Re}\langle O,-\mathcal L_{SU(d)}(O)\rangle_\rho\ge\|O\|_\rho^2$ for every $O\in\mathrm{comm}(SU(d))^{\perp\rho}$; (c) $\mathrm{gap}(\mathcal L_{SU(d)})=1$.
--
--   Differences from the source:
--   - encoding: the Gell-Mann matrices: traceless Hermitian generators with Tr(λ_αλ_β) = 2δ_αβ, (2.22) → any family `G : GellMann d` with exactly these properties; the statement holds for every such family; reason: (2.22) is the only property the paper requires of the λ_α; any two such families are related by a real orthogonal change of basis
--   - encoding: gap / λ_min real numbers → EReal-valued gap/gapOn/minSpecOn (published DaviesMFHeis), an eigenvalue μ of L read as −Re μ, infimum of an empty set = ⊤; reason: Lean convention; the generators are KMS self-adjoint with real spectrum and the sets are non-empty for n ≥ 2
-- source:
--   Escobar, Lin, Ragone, Stubbs, On the Metastability of the Mean-Field Interchange Model for Local Dimension ≥3, arXiv:2610.01987v2, Lemma F.1, p. 40

import Mathlib
import Definitions.hex_db.hex_94.Def_MFInterchange_FreeEnergy

open Matrix Filter Topology

namespace MFInterchange

/-- **Lemma F.1** (arXiv:2610.01987v2, p. 40). `ker L_SU(d) = comm(SU(d))`,
`−L_SU(d) ≥ 1` on `comm(SU(d))^{⊥ρ}` in the KMS inner product, and `gap(L_SU(d)) = 1`. -/
theorem lemma_F_1 (d n : ℕ) (hd : 2 ≤ d) (hn : 2 ≤ n) (G : GellMann d) (β : ℝ) (hβ : 0 < β) :
    LinearMap.ker (LSU G β n) = commSU d n ∧
    (∀ O ∈ kmsPerp β (Ham d n) (commSU d n), kmsN β O ^ 2 ≤ (kms β O (-(LSU G β n O))).re) ∧
    DaviesMFHeis.gap (LSU G β n) = 1 := by sorry

end MFInterchange

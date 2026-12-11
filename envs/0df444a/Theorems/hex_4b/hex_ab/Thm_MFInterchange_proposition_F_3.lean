-- Prove2me | Theorems.hex_4b.hex_ab.Thm_MFInterchange_proposition_F_3
-- name    : MFInterchange.proposition_F_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:06:08.592969+00:00
-- url     : https://prove2.me/theorems/4bab4215-056d-51f1-b288-bfb9accd8b1e
-- title:
--   Proposition F.3 — $\mathcal L_{\rm loc}=\frac1n\mathcal L_{SU(d)}+\mathcal L_{\rm rest}$ with $\mathcal L_{\rm rest}$ a Davies generator; $-\mathcal L_{\rm loc}\ge-\frac1n\mathcal L_{SU(d)}$
-- statement:
--   Setting (Section 2, p. 8): integers $n\ge 2$, $d\ge 2$, $\mathcal H=(\mathbb C^d)^{\otimes n}$ (operators are complex matrices indexed by words $[n]\to[d]$), $T_{ij}$ the swap of factors $i,j$, $H=-\frac1n\sum_{i<j}T_{ij}$, Gibbs state $\rho=e^{-\beta H}/\mathrm{Tr}\,e^{-\beta H}$, KMS inner product $\langle X,Y\rangle_\rho=\mathrm{Tr}(\rho^{1/2}X^\dagger\rho^{1/2}Y)$. $\lambda_1,\dots,\lambda_{d^2-1}$ are traceless Hermitian $d\times d$ matrices with $\mathrm{Tr}(\lambda_\alpha\lambda_\beta)=2\delta_{\alpha\beta}$ (2.22); $J^\alpha_i=(2d)^{-1/2}\lambda_\alpha^{(i)}$; $\mathcal L_{\rm loc}$ is the Davies generator (Definition 2.5, Heisenberg picture) of $H$ with the jumps $\{J^\alpha_i\}$ and the Metropolis weight $\gamma(\omega)=\min\{1,e^{-\beta\omega}\}$; Bohr components use the energy eigenprojections of $H$. $\Omega_{n,d}$ is the set of Young diagrams with $n$ boxes and at most $d$ rows, $\Pi_\lambda$ the projector onto $V^\lambda\otimes W^\lambda$. $\mathrm{gap}(\mathcal L)$ is the smallest non-zero eigenvalue of $-\mathcal L$.
--
--   For $n\ge2$, $d\ge2$, $\beta>0$, every Gell-Mann family: (a) there is a finite family $(B_k)$ of Hermitian operators on $\mathcal H$ such that $\mathcal L_{\rm loc}=\frac1n\mathcal L_{SU(d)}+\mathcal L_{\{B_k\}}$, where $\mathcal L_{\{B_k\}}$ is the Davies generator of $H$ with the jumps $B_k$ and the Metropolis weight; (b) $\mathrm{Re}\langle O,-\mathcal L_{\rm loc}(O)\rangle_\rho\ge\frac1n\mathrm{Re}\langle O,-\mathcal L_{SU(d)}(O)\rangle_\rho$ for every $O$.
--
--   Differences from the source:
--   - encoding: the Gell-Mann matrices: traceless Hermitian generators with Tr(λ_αλ_β) = 2δ_αβ, (2.22) → any family `G : GellMann d` with exactly these properties; the statement holds for every such family; reason: (2.22) is the only property the paper requires of the λ_α; any two such families are related by a real orthogonal change of basis
-- source:
--   Escobar, Lin, Ragone, Stubbs, On the Metastability of the Mean-Field Interchange Model for Local Dimension ≥3, arXiv:2610.01987v2, Proposition F.3, p. 42

import Mathlib
import Definitions.hex_db.hex_94.Def_MFInterchange_FreeEnergy

open Matrix Filter Topology

namespace MFInterchange

/-- **Proposition F.3** (arXiv:2610.01987v2, p. 42). `L_loc = (1/n) L_SU(d) + L_rest` with `L_rest`
the Davies generator of a finite family of Hermitian jumps; consequently `−L_loc ≥ −(1/n) L_SU(d)`
as quadratic forms in the KMS inner product. -/
theorem proposition_F_3 (d n : ℕ) (hd : 2 ≤ d) (hn : 2 ≤ n) (G : GellMann d) (β : ℝ)
    (hβ : 0 < β) :
    (∃ (m : ℕ) (B : Fin m → Op d n), (∀ k, (B k).IsHermitian) ∧
      Lloc G β n = ((1 : ℂ) / n) • LSU G β n +
        DaviesMFHeis.daviesGen (Ham_isHermitian d n) (DaviesMFHeis.metropolis β) B) ∧
    ∀ O : Op d n,
      (1 / (n : ℝ)) * (kms β O (-(LSU G β n O))).re ≤ (kms β O (-(Lloc G β n O))).re := by sorry

end MFInterchange

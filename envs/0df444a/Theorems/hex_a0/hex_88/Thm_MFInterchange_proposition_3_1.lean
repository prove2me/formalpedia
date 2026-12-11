-- Prove2me | Theorems.hex_a0.hex_88.Thm_MFInterchange_proposition_3_1
-- name    : MFInterchange.proposition_3_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:05:55.728512+00:00
-- url     : https://prove2.me/theorems/a08837df-dc82-5230-bacd-2fc47aa0d5d0
-- title:
--   Proposition 3.1 — $\mathcal A_d$, $\mathcal K_d$, $\mathrm{comm}(S_n)^{\perp\rho}$ are $\mathcal L_{\rm loc}$-invariant; $\mathrm{gap}(\mathcal L_{\rm loc})$ is the minimum over the sectors
-- statement:
--   Setting (Section 2, p. 8): integers $n\ge 2$, $d\ge 2$, $\mathcal H=(\mathbb C^d)^{\otimes n}$ (operators are complex matrices indexed by words $[n]\to[d]$), $T_{ij}$ the swap of factors $i,j$, $H=-\frac1n\sum_{i<j}T_{ij}$, Gibbs state $\rho=e^{-\beta H}/\mathrm{Tr}\,e^{-\beta H}$, KMS inner product $\langle X,Y\rangle_\rho=\mathrm{Tr}(\rho^{1/2}X^\dagger\rho^{1/2}Y)$. $\lambda_1,\dots,\lambda_{d^2-1}$ are traceless Hermitian $d\times d$ matrices with $\mathrm{Tr}(\lambda_\alpha\lambda_\beta)=2\delta_{\alpha\beta}$ (2.22); $J^\alpha_i=(2d)^{-1/2}\lambda_\alpha^{(i)}$; $\mathcal L_{\rm loc}$ is the Davies generator (Definition 2.5, Heisenberg picture) of $H$ with the jumps $\{J^\alpha_i\}$ and the Metropolis weight $\gamma(\omega)=\min\{1,e^{-\beta\omega}\}$; Bohr components use the energy eigenprojections of $H$. $\Omega_{n,d}$ is the set of Young diagrams with $n$ boxes and at most $d$ rows, $\Pi_\lambda$ the projector onto $V^\lambda\otimes W^\lambda$. $\mathrm{gap}(\mathcal L)$ is the smallest non-zero eigenvalue of $-\mathcal L$.
--
--   For $n\ge2$, $d\ge2$, $\beta>0$, every Gell-Mann family: with $\mathrm{comm}(G)$ the commutant of the $SU(d)$ action $Q$, resp. the $S_n$ action $P$, $\mathcal A_d=\mathrm{comm}(S_n)\cap\mathrm{comm}(SU(d))$, $\mathcal K_d=\mathrm{comm}(S_n)\cap\mathrm{comm}(SU(d))^{\perp\rho}$ and $\mathrm{comm}(S_n)^{\perp\rho}$ (KMS-orthogonal complements), $\mathcal L_{\rm loc}$ maps each of $\mathcal A_d$, $\mathcal K_d$, $\mathrm{comm}(S_n)^{\perp\rho}$ into itself, and $\mathrm{gap}(\mathcal L_{\rm loc})=\min\{\mathrm{gap}(\mathcal L_{\rm loc}|_{\mathcal A_d}),\ \lambda_{\min}(-\mathcal L_{\rm loc}|_{\mathcal K_d}),\ \lambda_{\min}(-\mathcal L_{\rm loc}|_{\mathrm{comm}(S_n)^{\perp\rho}})\}$; here $\mathrm{gap}(\mathcal L|_V)$ is the smallest non-zero eigenvalue of $-\mathcal L$ on eigenvectors in $V$ and $\lambda_{\min}(-\mathcal L|_V)$ the smallest eigenvalue.
--
--   Differences from the source:
--   - encoding: the Gell-Mann matrices: traceless Hermitian generators with Tr(λ_αλ_β) = 2δ_αβ, (2.22) → any family `G : GellMann d` with exactly these properties; the statement holds for every such family; reason: (2.22) is the only property the paper requires of the λ_α; any two such families are related by a real orthogonal change of basis
--   - encoding: gap / λ_min real numbers → EReal-valued gap/gapOn/minSpecOn (published DaviesMFHeis), an eigenvalue μ of L read as −Re μ, infimum of an empty set = ⊤; reason: Lean convention; the generators are KMS self-adjoint with real spectrum and the sets are non-empty for n ≥ 2
-- source:
--   Escobar, Lin, Ragone, Stubbs, On the Metastability of the Mean-Field Interchange Model for Local Dimension ≥3, arXiv:2610.01987v2, Proposition 3.1, p. 13

import Mathlib
import Definitions.hex_db.hex_94.Def_MFInterchange_FreeEnergy

open Matrix Filter Topology

namespace MFInterchange

/-- **Proposition 3.1** (arXiv:2610.01987v2, p. 13). `A_d`, `K_d` and `comm(S_n)^{⊥ρ}` are invariant
under `L_loc`, and `gap(L_loc) = min{gap(L_loc|A_d), λ_min(−L_loc|K_d), λ_min(−L_loc|comm(S_n)^{⊥ρ})}`. -/
theorem proposition_3_1 (d n : ℕ) (hd : 2 ≤ d) (hn : 2 ≤ n) (G : GellMann d) (β : ℝ)
    (hβ : 0 < β) :
    (∀ X ∈ Ad d n, Lloc G β n X ∈ Ad d n) ∧
    (∀ X ∈ Kd d n β, Lloc G β n X ∈ Kd d n β) ∧
    (∀ X ∈ SnPerp d n β, Lloc G β n X ∈ SnPerp d n β) ∧
    DaviesMFHeis.gap (Lloc G β n) =
      min (DaviesMFHeis.gapOn (Lloc G β n) (Ad d n))
        (min (DaviesMFHeis.minSpecOn (Lloc G β n) (Kd d n β))
          (DaviesMFHeis.minSpecOn (Lloc G β n) (SnPerp d n β))) := by sorry

end MFInterchange

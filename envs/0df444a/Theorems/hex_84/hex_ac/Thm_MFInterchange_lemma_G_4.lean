-- Prove2me | Theorems.hex_84.hex_ac.Thm_MFInterchange_lemma_G_4
-- name    : MFInterchange.lemma_G_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:06:38.149723+00:00
-- url     : https://prove2.me/theorems/84ac62d6-72c8-51a7-9242-e26595c202ad
-- title:
--   Lemma G.4 — single-site jumps have Bohr bandwidth $\le\Omega_d=d+1$ and modular norm $\le C_de^{\beta(d+1)/4}$, uniformly in $n$
-- statement:
--   Setting (Section 2, p. 8): integers $n\ge 2$, $d\ge 2$, $\mathcal H=(\mathbb C^d)^{\otimes n}$ (operators are complex matrices indexed by words $[n]\to[d]$), $T_{ij}$ the swap of factors $i,j$, $H=-\frac1n\sum_{i<j}T_{ij}$, Gibbs state $\rho=e^{-\beta H}/\mathrm{Tr}\,e^{-\beta H}$, KMS inner product $\langle X,Y\rangle_\rho=\mathrm{Tr}(\rho^{1/2}X^\dagger\rho^{1/2}Y)$. $\lambda_1,\dots,\lambda_{d^2-1}$ are traceless Hermitian $d\times d$ matrices with $\mathrm{Tr}(\lambda_\alpha\lambda_\beta)=2\delta_{\alpha\beta}$ (2.22); $J^\alpha_i=(2d)^{-1/2}\lambda_\alpha^{(i)}$; $\mathcal L_{\rm loc}$ is the Davies generator (Definition 2.5, Heisenberg picture) of $H$ with the jumps $\{J^\alpha_i\}$ and the Metropolis weight $\gamma(\omega)=\min\{1,e^{-\beta\omega}\}$; Bohr components use the energy eigenprojections of $H$. $\Omega_{n,d}$ is the set of Young diagrams with $n$ boxes and at most $d$ rows, $\Pi_\lambda$ the projector onto $V^\lambda\otimes W^\lambda$. $\mathrm{gap}(\mathcal L)$ is the smallest non-zero eigenvalue of $-\mathcal L$.
--
--   For every $d\ge2$ there is $C_d<\infty$ such that for every Gell-Mann family, every $n\ge2$, $\beta>0$, site $i$ and $\alpha\in\{1,\dots,d^2-1\}$: (a) the Bohr component $J^\alpha_i(\omega)$ (w.r.t. $H$) vanishes whenever $|\omega|>d+1$; (b) $\Gamma_\beta(J^\alpha_i)\le C_de^{\beta(d+1)/4}$, with $\Gamma_\beta$ the modular norm (G.16).
--
--   Differences from the source:
--   - encoding: the Gell-Mann matrices: traceless Hermitian generators with Tr(λ_αλ_β) = 2δ_αβ, (2.22) → any family `G : GellMann d` with exactly these properties; the statement holds for every such family; reason: (2.22) is the only property the paper requires of the λ_α; any two such families are related by a real orthogonal change of basis
--   - reading: "there are constants Ω_d, C_d < ∞ independent of n … One may take Ω_d = d + 1" → Ω_d = d + 1 fixed; ∃ C_d after d, before the Gell-Mann family, n, β, i, α; reason: the "one may take Ω_d = d + 1" form, which implies the ∃ Ω_d form
-- source:
--   Escobar, Lin, Ragone, Stubbs, On the Metastability of the Mean-Field Interchange Model for Local Dimension ≥3, arXiv:2610.01987v2, Lemma G.4, p. 45

import Mathlib
import Definitions.hex_db.hex_94.Def_MFInterchange_FreeEnergy

open Matrix Filter Topology

namespace MFInterchange

/-- **Lemma G.4** (arXiv:2610.01987v2, p. 45). With `Ω_d = d + 1`: there is `C_d < ∞`, independent of
`n`, such that every normalized local jump has `J^α_i(ω) = 0` for `|ω| > Ω_d` and
`Γ_β(J^α_i) ≤ C_d e^{βΩ_d/4}`. -/
theorem lemma_G_4 (d : ℕ) (hd : 2 ≤ d) :
    ∃ Cd : ℝ, ∀ (G : GellMann d) (n : ℕ), 2 ≤ n → ∀ β : ℝ, 0 < β →
      ∀ (i : Fin n) (α : Fin (d ^ 2 - 1)),
        (∀ ω : ℝ, (d : ℝ) + 1 < |ω| → MFHeisGibbs.bohrComp (Ham_isHermitian d n) (J G i α) ω = 0) ∧
        modNorm β (Ham d n) (J G i α) ≤ Cd * Real.exp (β * ((d : ℝ) + 1) / 4) := by sorry

end MFInterchange

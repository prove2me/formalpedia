-- Prove2me | Theorems.hex_96.hex_c3.Thm_MFInterchange_lemma_D_6
-- name    : MFInterchange.lemma_D_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:07:04.121184+00:00
-- url     : https://prove2.me/theorems/96c37588-f08c-52e8-827d-6d546d21e8c6
-- title:
--   Lemma D.6 — $\mathrm{gap}(L)\ge e^{-C_{\beta,d}n}$ for all large $n$
-- statement:
--   Setting (Section 2, p. 8): integers $n\ge 2$, $d\ge 2$, $\mathcal H=(\mathbb C^d)^{\otimes n}$ (operators are complex matrices indexed by words $[n]\to[d]$), $T_{ij}$ the swap of factors $i,j$, $H=-\frac1n\sum_{i<j}T_{ij}$, Gibbs state $\rho=e^{-\beta H}/\mathrm{Tr}\,e^{-\beta H}$, KMS inner product $\langle X,Y\rangle_\rho=\mathrm{Tr}(\rho^{1/2}X^\dagger\rho^{1/2}Y)$. $\lambda_1,\dots,\lambda_{d^2-1}$ are traceless Hermitian $d\times d$ matrices with $\mathrm{Tr}(\lambda_\alpha\lambda_\beta)=2\delta_{\alpha\beta}$ (2.22); $J^\alpha_i=(2d)^{-1/2}\lambda_\alpha^{(i)}$; $\mathcal L_{\rm loc}$ is the Davies generator (Definition 2.5, Heisenberg picture) of $H$ with the jumps $\{J^\alpha_i\}$ and the Metropolis weight $\gamma(\omega)=\min\{1,e^{-\beta\omega}\}$; Bohr components use the energy eigenprojections of $H$. $\Omega_{n,d}$ is the set of Young diagrams with $n$ boxes and at most $d$ rows, $\Pi_\lambda$ the projector onto $V^\lambda\otimes W^\lambda$. $\mathrm{gap}(\mathcal L)$ is the smallest non-zero eigenvalue of $-\mathcal L$.
--
--   For every $d\ge3$ and $\beta>0$ there are $C>0$ and $N$ such that for every Gell-Mann family and every $n\ge N$: $\mathrm{gap}(L)\ge e^{-Cn}$, where $L$ is the $|\Omega_{n,d}|\times|\Omega_{n,d}|$ Young diagram generator of $\mathcal L_{\rm loc}$ (3.19) and $\mathrm{gap}(L)$ the smallest non-zero eigenvalue of $-L$.
--
--   Differences from the source:
--   - encoding: the Gell-Mann matrices: traceless Hermitian generators with Tr(λ_αλ_β) = 2δ_αβ, (2.22) → any family `G : GellMann d` with exactly these properties; the statement holds for every such family; reason: (2.22) is the only property the paper requires of the λ_α; any two such families are related by a real orthogonal change of basis
--   - encoding: Π_λ the orthogonal projector onto V^λ ⊗ W^λ; dim V^λ, dim W^λ → Π_λ = QAlgorithms.Schur.isotypicProjector λ (the λ-isotypic central idempotent of the S_n tensor action), dim W^λ = finrank of the published Specht module, dim V^λ = finrank of the published Schur module (image of the Young symmetrizer); reason: by Schur–Weyl duality (Theorem 2.1) these are the paper's objects; no instance changes
--   - encoding: L ∈ R^{|Ω_{n,d}|×|Ω_{n,d}|} and gap(L) the smallest non-zero eigenvalue of −L → L as a complex matrix with entries Tr(Π_λ L_loc(Π_μ))/Tr(Π_λ) (3.19) (real by Corollary 3.4); gap(L) = DaviesMFHeis.matGap; reason: Lean convention; same matrix and spectrum
--   - reading: Ω(·), Θ(·), "for all sufficiently large n", constants depending only on β and d → ∃ constants (and a threshold N) chosen after d and β and before the Gell-Mann family and n, then ∀ n ≥ N; reason: standard reading of the asymptotic notation with d and β fixed (p. 8: "we keep d and β fixed when taking n → ∞")
-- source:
--   Escobar, Lin, Ragone, Stubbs, On the Metastability of the Mean-Field Interchange Model for Local Dimension ≥3, arXiv:2610.01987v2, Lemma D.6, p. 34

import Mathlib
import Definitions.hex_db.hex_94.Def_MFInterchange_FreeEnergy

open Matrix Filter Topology

namespace MFInterchange

/-- **Lemma D.6** (arXiv:2610.01987v2, p. 34). For fixed `d` and `β > 0` there is `C_{β,d} < ∞` with
`gap(L) ≥ e^{−C_{β,d} n}` for every sufficiently large `n`. -/
theorem lemma_D_6 (d : ℕ) (hd : 3 ≤ d) (β : ℝ) (hβ : 0 < β) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ (G : GellMann d) (n : ℕ), N ≤ n →
      ((Real.exp (-(C * n)) : ℝ) : EReal) ≤ DaviesMFHeis.matGap (chain G β n) := by sorry

end MFInterchange

-- Prove2me | Theorems.hex_4d.hex_a8.Thm_MFInterchange_theorem_D_7
-- name    : MFInterchange.theorem_D_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:07:25.662479+00:00
-- url     : https://prove2.me/theorems/4da83cd1-0afc-5f32-bfb7-2488aa06ea8d
-- title:
--   Theorem D.7 — metastable window: $e^{-Cn}\le\mathrm{gap}(L)\le e^{-cn}$ for all large $n$
-- statement:
--   Setting (Section 2, p. 8): integers $n\ge 2$, $d\ge 2$, $\mathcal H=(\mathbb C^d)^{\otimes n}$ (operators are complex matrices indexed by words $[n]\to[d]$), $T_{ij}$ the swap of factors $i,j$, $H=-\frac1n\sum_{i<j}T_{ij}$, Gibbs state $\rho=e^{-\beta H}/\mathrm{Tr}\,e^{-\beta H}$, KMS inner product $\langle X,Y\rangle_\rho=\mathrm{Tr}(\rho^{1/2}X^\dagger\rho^{1/2}Y)$. $\lambda_1,\dots,\lambda_{d^2-1}$ are traceless Hermitian $d\times d$ matrices with $\mathrm{Tr}(\lambda_\alpha\lambda_\beta)=2\delta_{\alpha\beta}$ (2.22); $J^\alpha_i=(2d)^{-1/2}\lambda_\alpha^{(i)}$; $\mathcal L_{\rm loc}$ is the Davies generator (Definition 2.5, Heisenberg picture) of $H$ with the jumps $\{J^\alpha_i\}$ and the Metropolis weight $\gamma(\omega)=\min\{1,e^{-\beta\omega}\}$; Bohr components use the energy eigenprojections of $H$. $\Omega_{n,d}$ is the set of Young diagrams with $n$ boxes and at most $d$ rows, $\Pi_\lambda$ the projector onto $V^\lambda\otimes W^\lambda$. $\mathrm{gap}(\mathcal L)$ is the smallest non-zero eigenvalue of $-\mathcal L$.
--
--   For every $d\ge3$ and $\beta$ with $\beta_{\min}(d)<\beta<d$ (including $\beta=\beta_c(d)$) there are $0<c<C$ and $N$ such that for every Gell-Mann family and every $n\ge N$: $e^{-Cn}\le\mathrm{gap}(L)\le e^{-cn}$, $L$ the Young diagram generator of $\mathcal L_{\rm loc}$ (Metropolis weight).
--
--   Differences from the source:
--   - encoding: the Gell-Mann matrices: traceless Hermitian generators with Tr(λ_αλ_β) = 2δ_αβ, (2.22) → any family `G : GellMann d` with exactly these properties; the statement holds for every such family; reason: (2.22) is the only property the paper requires of the λ_α; any two such families are related by a real orthogonal change of basis
--   - encoding: Π_λ the orthogonal projector onto V^λ ⊗ W^λ; dim V^λ, dim W^λ → Π_λ = QAlgorithms.Schur.isotypicProjector λ (the λ-isotypic central idempotent of the S_n tensor action), dim W^λ = finrank of the published Specht module, dim V^λ = finrank of the published Schur module (image of the Young symmetrizer); reason: by Schur–Weyl duality (Theorem 2.1) these are the paper's objects; no instance changes
--   - encoding: L ∈ R^{|Ω_{n,d}|×|Ω_{n,d}|} and gap(L) the smallest non-zero eigenvalue of −L → L as a complex matrix with entries Tr(Π_λ L_loc(Π_μ))/Tr(Π_λ) (3.19) (real by Corollary 3.4); gap(L) = DaviesMFHeis.matGap; reason: Lean convention; same matrix and spectrum
--   - reading: Ω(·), Θ(·), "for all sufficiently large n", constants depending only on β and d → ∃ constants (and a threshold N) chosen after d and β and before the Gell-Mann family and n, then ∀ n ≥ N; reason: standard reading of the asymptotic notation with d and β fixed (p. 8: "we keep d and β fixed when taking n → ∞")
--   - encoding: β_min(d) = min_{r>1} β_d(r) → βmin d = sInf {β_d(r) : r > 1}; reason: the minimum is attained for d ≥ 3 (Section C.2), so infimum = minimum
-- source:
--   Escobar, Lin, Ragone, Stubbs, On the Metastability of the Mean-Field Interchange Model for Local Dimension ≥3, arXiv:2610.01987v2, Theorem D.7, p. 35

import Mathlib
import Definitions.hex_db.hex_94.Def_MFInterchange_FreeEnergy

open Matrix Filter Topology

namespace MFInterchange

/-- **Theorem D.7** (arXiv:2610.01987v2, p. 35). If `β_min(d) < β < d`, there are
`0 < c_{β,d} < C_{β,d} < ∞` with `e^{−C_{β,d} n} ≤ gap(L) ≤ e^{−c_{β,d} n}` for all large `n`. -/
theorem theorem_D_7 (d : ℕ) (hd : 3 ≤ d) (β : ℝ) (h₁ : βmin d < β)
    (h₂ : β < d) :
    ∃ c C : ℝ, 0 < c ∧ c < C ∧ ∃ N : ℕ, ∀ (G : GellMann d) (n : ℕ), N ≤ n →
      ((Real.exp (-(C * n)) : ℝ) : EReal) ≤ DaviesMFHeis.matGap (chain G β n) ∧
      DaviesMFHeis.matGap (chain G β n) ≤ ((Real.exp (-(c * n)) : ℝ) : EReal) := by sorry

end MFInterchange

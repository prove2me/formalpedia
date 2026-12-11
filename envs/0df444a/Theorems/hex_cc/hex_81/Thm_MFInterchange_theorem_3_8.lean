-- Prove2me | Theorems.hex_cc.hex_81.Thm_MFInterchange_theorem_3_8
-- name    : MFInterchange.theorem_3_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:07:37.1552+00:00
-- url     : https://prove2.me/theorems/cc817d99-a244-5c7c-80c2-3185c530cf24
-- title:
--   Theorem 3.8 — Young diagram sector: $\mathrm{gap}\ge n^{-C}$ off the window, $e^{-Cn}\le\mathrm{gap}\le e^{-cn}$ inside it
-- statement:
--   Setting (Section 2, p. 8): integers $n\ge 2$, $d\ge 2$, $\mathcal H=(\mathbb C^d)^{\otimes n}$ (operators are complex matrices indexed by words $[n]\to[d]$), $T_{ij}$ the swap of factors $i,j$, $H=-\frac1n\sum_{i<j}T_{ij}$, Gibbs state $\rho=e^{-\beta H}/\mathrm{Tr}\,e^{-\beta H}$, KMS inner product $\langle X,Y\rangle_\rho=\mathrm{Tr}(\rho^{1/2}X^\dagger\rho^{1/2}Y)$. $\lambda_1,\dots,\lambda_{d^2-1}$ are traceless Hermitian $d\times d$ matrices with $\mathrm{Tr}(\lambda_\alpha\lambda_\beta)=2\delta_{\alpha\beta}$ (2.22); $J^\alpha_i=(2d)^{-1/2}\lambda_\alpha^{(i)}$; $\mathcal L_{\rm loc}$ is the Davies generator (Definition 2.5, Heisenberg picture) of $H$ with the jumps $\{J^\alpha_i\}$ and the Metropolis weight $\gamma(\omega)=\min\{1,e^{-\beta\omega}\}$; Bohr components use the energy eigenprojections of $H$. $\Omega_{n,d}$ is the set of Young diagrams with $n$ boxes and at most $d$ rows, $\Pi_\lambda$ the projector onto $V^\lambda\otimes W^\lambda$. $\mathrm{gap}(\mathcal L)$ is the smallest non-zero eigenvalue of $-\mathcal L$.
--
--   For every $d\ge3$ (Metropolis weight): (i) for every $\beta>0$ with $\beta<\beta_{\min}(d)$ or $\beta>d$ there are $C$ and $N$ such that for every Gell-Mann family and every $n\ge N$: $\mathrm{gap}(L)=\mathrm{gap}(\mathcal L_{\rm loc}|_{\mathcal A_d})$ and $\mathrm{gap}(L)\ge n^{-C}$; (ii) for every $\beta$ with $\beta_{\min}(d)<\beta<d$ there are $0<c<C$ and $N$ such that for every Gell-Mann family and every $n\ge N$: $\mathrm{gap}(L)=\mathrm{gap}(\mathcal L_{\rm loc}|_{\mathcal A_d})$ and $e^{-Cn}\le\mathrm{gap}(L)\le e^{-cn}$.
--
--   Differences from the source:
--   - encoding: the Gell-Mann matrices: traceless Hermitian generators with Tr(λ_αλ_β) = 2δ_αβ, (2.22) → any family `G : GellMann d` with exactly these properties; the statement holds for every such family; reason: (2.22) is the only property the paper requires of the λ_α; any two such families are related by a real orthogonal change of basis
--   - encoding: Π_λ the orthogonal projector onto V^λ ⊗ W^λ; dim V^λ, dim W^λ → Π_λ = QAlgorithms.Schur.isotypicProjector λ (the λ-isotypic central idempotent of the S_n tensor action), dim W^λ = finrank of the published Specht module, dim V^λ = finrank of the published Schur module (image of the Young symmetrizer); reason: by Schur–Weyl duality (Theorem 2.1) these are the paper's objects; no instance changes
--   - encoding: L ∈ R^{|Ω_{n,d}|×|Ω_{n,d}|} and gap(L) the smallest non-zero eigenvalue of −L → L as a complex matrix with entries Tr(Π_λ L_loc(Π_μ))/Tr(Π_λ) (3.19) (real by Corollary 3.4); gap(L) = DaviesMFHeis.matGap; reason: Lean convention; same matrix and spectrum
--   - encoding: gap / λ_min real numbers → EReal-valued gap/gapOn/minSpecOn (published DaviesMFHeis), an eigenvalue μ of L read as −Re μ, infimum of an empty set = ⊤; reason: Lean convention; the generators are KMS self-adjoint with real spectrum and the sets are non-empty for n ≥ 2
--   - reading: Ω(·), Θ(·), "for all sufficiently large n", constants depending only on β and d → ∃ constants (and a threshold N) chosen after d and β and before the Gell-Mann family and n, then ∀ n ≥ N; reason: standard reading of the asymptotic notation with d and β fixed (p. 8: "we keep d and β fixed when taking n → ∞")
--   - encoding: β_min(d) = min_{r>1} β_d(r) → βmin d = sInf {β_d(r) : r > 1}; reason: the minimum is attained for d ≥ 3 (Section C.2), so infimum = minimum
-- source:
--   Escobar, Lin, Ragone, Stubbs, On the Metastability of the Mean-Field Interchange Model for Local Dimension ≥3, arXiv:2610.01987v2, Theorem 3.8, p. 18

import Mathlib
import Definitions.hex_db.hex_94.Def_MFInterchange_FreeEnergy

open Matrix Filter Topology

namespace MFInterchange

/-- **Theorem 3.8** (arXiv:2610.01987v2, p. 18). Fix `d ≥ 3`, Metropolis weights.
(i) If `0 < β < β_min(d)` or `β > d`: `gap(L) = gap(L_loc|A_d) ≥ n^{−C_{β,d}}` for all large `n`.
(ii) If `β_min(d) < β < d`: `e^{−C_{β,d} n} ≤ gap(L) = gap(L_loc|A_d) ≤ e^{−c_{β,d} n}` for all large
`n`, with `0 < c_{β,d} < C_{β,d}`. -/
theorem theorem_3_8 (d : ℕ) (hd : 3 ≤ d) :
    (∀ β : ℝ, 0 < β → (β < βmin d ∨ (d : ℝ) < β) → ∃ C : ℝ, ∃ N : ℕ, ∀ (G : GellMann d) (n : ℕ), N ≤ n →
      DaviesMFHeis.matGap (chain G β n) = DaviesMFHeis.gapOn (Lloc G β n) (Ad d n) ∧
      (((n : ℝ) ^ (-C) : ℝ) : EReal) ≤ DaviesMFHeis.matGap (chain G β n)) ∧
    (∀ β : ℝ, βmin d < β → β < d → ∃ c C : ℝ, 0 < c ∧ c < C ∧ ∃ N : ℕ, ∀ (G : GellMann d) (n : ℕ), N ≤ n →
      DaviesMFHeis.matGap (chain G β n) = DaviesMFHeis.gapOn (Lloc G β n) (Ad d n) ∧
      ((Real.exp (-(C * n)) : ℝ) : EReal) ≤ DaviesMFHeis.matGap (chain G β n) ∧
      DaviesMFHeis.matGap (chain G β n) ≤ ((Real.exp (-(c * n)) : ℝ) : EReal)) := by sorry

end MFInterchange

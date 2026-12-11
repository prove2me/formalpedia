-- Prove2me | Theorems.hex_9f.hex_06.Thm_MFInterchange_theorem_1_1
-- name    : MFInterchange.theorem_1_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:07:37.181666+00:00
-- url     : https://prove2.me/theorems/9f060f9b-f045-5732-bd35-4bb0cdf323f1
-- title:
--   Theorem 1.1 (Dynamical Phase Diagram) — $\mathrm{gap}(\mathcal L_{\rm loc})$: $\Omega(n^{-c_1})$ for $\beta<\beta_{\min}(d)$, $e^{-\Theta(n)}$ on $(\beta_{\min}(d),d)$, $\Omega(n^{-c_2})$ if $\beta>d$
-- statement:
--   Setting (Section 2, p. 8): integers $n\ge 2$, $d\ge 2$, $\mathcal H=(\mathbb C^d)^{\otimes n}$ (operators are complex matrices indexed by words $[n]\to[d]$), $T_{ij}$ the swap of factors $i,j$, $H=-\frac1n\sum_{i<j}T_{ij}$, Gibbs state $\rho=e^{-\beta H}/\mathrm{Tr}\,e^{-\beta H}$, KMS inner product $\langle X,Y\rangle_\rho=\mathrm{Tr}(\rho^{1/2}X^\dagger\rho^{1/2}Y)$. $\lambda_1,\dots,\lambda_{d^2-1}$ are traceless Hermitian $d\times d$ matrices with $\mathrm{Tr}(\lambda_\alpha\lambda_\beta)=2\delta_{\alpha\beta}$ (2.22); $J^\alpha_i=(2d)^{-1/2}\lambda_\alpha^{(i)}$; $\mathcal L_{\rm loc}$ is the Davies generator (Definition 2.5, Heisenberg picture) of $H$ with the jumps $\{J^\alpha_i\}$ and the Metropolis weight $\gamma(\omega)=\min\{1,e^{-\beta\omega}\}$; Bohr components use the energy eigenprojections of $H$. $\Omega_{n,d}$ is the set of Young diagrams with $n$ boxes and at most $d$ rows, $\Pi_\lambda$ the projector onto $V^\lambda\otimes W^\lambda$. $\mathrm{gap}(\mathcal L)$ is the smallest non-zero eigenvalue of $-\mathcal L$.
--
--   Fix $d\ge3$ and $\beta>0$, with $\beta_{\min}(d)=\min_{r>1}\frac{r+d-1}{r-1}\log r$. (high temperature) If $\beta<\beta_{\min}(d)$, there are $c_1>0$, $K>0$ and $N$ such that $\mathrm{gap}(\mathcal L_{\rm loc})\ge Kn^{-c_1}$ for every Gell-Mann family and every $n\ge N$. (metastable window) If $\beta_{\min}(d)<\beta<d$, there are $0<c\le C$ and $N$ such that $e^{-Cn}\le\mathrm{gap}(\mathcal L_{\rm loc})\le e^{-cn}$ for every Gell-Mann family and every $n\ge N$. (low temperature) If $\beta>d$, there are $c_2>0$, $K>0$ and $N$ such that $\mathrm{gap}(\mathcal L_{\rm loc})\ge Kn^{-c_2}$ for every Gell-Mann family and every $n\ge N$. Here $\mathcal L_{\rm loc}$ acts on $B((\mathbb C^d)^{\otimes n})$ and $\mathrm{gap}$ is the smallest non-zero eigenvalue of $-\mathcal L_{\rm loc}$; the endpoints $\beta=\beta_{\min}(d)$ and $\beta=d$ carry no claim, as in the paper.
--
--   Differences from the source:
--   - encoding: the Gell-Mann matrices: traceless Hermitian generators with Tr(λ_αλ_β) = 2δ_αβ, (2.22) → any family `G : GellMann d` with exactly these properties; the statement holds for every such family; reason: (2.22) is the only property the paper requires of the λ_α; any two such families are related by a real orthogonal change of basis
--   - encoding: gap / λ_min real numbers → EReal-valued gap/gapOn/minSpecOn (published DaviesMFHeis), an eigenvalue μ of L read as −Re μ, infimum of an empty set = ⊤; reason: Lean convention; the generators are KMS self-adjoint with real spectrum and the sets are non-empty for n ≥ 2
--   - reading: Ω(·), Θ(·), "for all sufficiently large n", constants depending only on β and d → ∃ constants (and a threshold N) chosen after d and β and before the Gell-Mann family and n, then ∀ n ≥ N; reason: standard reading of the asymptotic notation with d and β fixed (p. 8: "we keep d and β fixed when taking n → ∞")
--   - encoding: β_min(d) = min_{r>1} β_d(r) → βmin d = sInf {β_d(r) : r > 1}; reason: the minimum is attained for d ≥ 3 (Section C.2), so infimum = minimum
-- source:
--   Escobar, Lin, Ragone, Stubbs, On the Metastability of the Mean-Field Interchange Model for Local Dimension ≥3, arXiv:2610.01987v2, Theorem 1.1, p. 5

import Mathlib
import Definitions.hex_db.hex_94.Def_MFInterchange_FreeEnergy

open Matrix Filter Topology

namespace MFInterchange

/-- **Theorem 1.1 (Dynamical Phase Diagram)** (arXiv:2610.01987v2, p. 5). Fix `d ≥ 3` and `β > 0`.
The spectral gap of the local Davies generator satisfies `gap(L_loc) = Ω(n^{−c₁})` if `β < β_min(d)`,
`gap(L_loc) = exp(−Θ_{β,d}(n))` if `β_min(d) < β < d`, and `gap(L_loc) = Ω(n^{−c₂})` if `β > d`,
with positive constants depending only on `β` and `d`. -/
theorem theorem_1_1 (d : ℕ) (hd : 3 ≤ d) (β : ℝ) (hβ : 0 < β) :
    (β < βmin d → ∃ c₁ K : ℝ, 0 < c₁ ∧ 0 < K ∧ ∃ N : ℕ, ∀ (G : GellMann d) (n : ℕ), N ≤ n →
      ((K * (n : ℝ) ^ (-c₁) : ℝ) : EReal) ≤ DaviesMFHeis.gap (Lloc G β n)) ∧
    (βmin d < β → β < d → ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∃ N : ℕ, ∀ (G : GellMann d) (n : ℕ), N ≤ n →
      ((Real.exp (-(C * n)) : ℝ) : EReal) ≤ DaviesMFHeis.gap (Lloc G β n) ∧
      DaviesMFHeis.gap (Lloc G β n) ≤ ((Real.exp (-(c * n)) : ℝ) : EReal)) ∧
    ((d : ℝ) < β → ∃ c₂ K : ℝ, 0 < c₂ ∧ 0 < K ∧ ∃ N : ℕ, ∀ (G : GellMann d) (n : ℕ), N ≤ n →
      ((K * (n : ℝ) ^ (-c₂) : ℝ) : EReal) ≤ DaviesMFHeis.gap (Lloc G β n)) := by sorry

end MFInterchange

-- Prove2me | Theorems.hex_90.hex_43.Thm_DaviesMFHeis_corollary_C_4
-- name    : DaviesMFHeis.corollary_C_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:15:13.35204+00:00
-- url     : https://prove2.me/theorems/904328ae-287a-5d5e-b602-00d9deacc883
-- title:
--   Corollary C.4 — single-site spin operators are band-diagonal: $S^\alpha_i(\omega)\ne0$ only if $|\omega|\le1$ (corrected: $H=-S^2_{\rm tot}/n$)
-- statement:
--   Throughout, $n\ge 1$ qubits carry the spin-$\tfrac12$ operators $S^\alpha_i=\sigma^\alpha_i/2$ ($\alpha\in\{X,Y,Z\}$), $S^\alpha_{\rm tot}=\sum_i S^\alpha_i$ and $S^2_{\rm tot}=\sum_\alpha (S^\alpha_{\rm tot})^2$. The Hamiltonian is $H=-\frac1n S^2_{\rm tot}$, with energy $E_s=-s(s+1)/n$ on the spin-$s$ projection $\Pi_s$ (the eigenprojection of $S^2_{\rm tot}$ for $s(s+1)$), $s\in\mathcal S=\{n/2-k:\ k\in\mathbb N,\ 2k\le n\}$. The Gibbs state is $\rho=e^{-\beta H}/Z_\beta$, the KMS inner product is $\langle X,Y\rangle_\rho=\mathrm{Tr}[\rho^{1/2}X^\dagger\rho^{1/2}Y]$, and $\mathcal L_{\rm loc}$ is the Davies generator (Definition 2.5) of $H$ with the $3n$ single-site jumps $S^\alpha_i$ and the Metropolis weight $\gamma(\omega)=\min\{1,e^{-\beta\omega}\}$.
--
--   **Corollary C.4 (local operators are band-diagonal).** For every $n\ge1$, site $i$, direction $\alpha$ and $\omega\in\mathbb R$: if the Bohr component $S^\alpha_i(\omega)=\sum_\lambda\Pi_{\lambda+\omega}S^\alpha_i\Pi_\lambda$ of $S^\alpha_i$ with respect to $H$ is nonzero, then
--
--   $$|\omega|\le 1 .$$
--
--   The paper states $\omega=O(1)$; the constant $1$ is the largest energy gap $|E_{s\pm1}-E_s|=2s/n,\ 2(s+1)/n$ between neighbouring spins. The band property drives the comparison arguments of Appendix E.
--
--   Differences from the source:
--   - correction: H = −(1/n) Σ_{i<j} S_i·S_j (Eq. (1.1), p. 2) → H = −(1/n) S²_tot = 2·H_(1.1) − 3/4, energies −s(s+1)/n (MFHeisGibbs.Hn); reason: every computation of the paper uses the energies −s(s+1)/n: Remark 2.4 (p. 7), ρΠ_s = Z⁻¹e^{(β/n)s(s+1)}Π_s (p. 14), Z_β and π(s) in (D.8) (p. 38); by (A.16)–(A.17) (p. 29) these are the energies of 2H_(1.1) − 3/4; the shift changes neither ρ nor any Bohr frequency, while (1.1) taken literally halves every energy gap and moves the critical point from β = 2 to β = 4
--   - generalization: ω = O(1) → |ω| ≤ 1, an explicit constant independent of n, i and α; reason: an explicit constant is a particular O(1)
-- source:
--   Basso, Bergamaschi, Lin, Ragone, Stubbs, Spectral Gap of the Davies Generator for the Mean-Field Heisenberg Model, arXiv:2607.21798v1, Corollary C.4, p. 35

import Definitions.hex_83.hex_65.Def_DaviesMFHeis_Model

open Matrix MFHeisGibbs Set

namespace DaviesMFHeis

/-- **Corollary C.4** (p. 35), with the explicit band width `1`: for every `n`, site `i` and
direction `α`, the Bohr component `S^α_i(ω)` is nonzero only if `|ω| ≤ 1`. -/
theorem corollary_C_4 (n : ℕ) (hn : 1 ≤ n) (i : Fin n) (α : Fin 3) (ω : ℝ)
    (hω : bohrComp (Hn_isHermitian n) (spinAt i α) ω ≠ 0) : |ω| ≤ 1 := by sorry

end DaviesMFHeis

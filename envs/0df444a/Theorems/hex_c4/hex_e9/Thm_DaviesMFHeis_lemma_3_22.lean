-- Prove2me | Theorems.hex_c4.hex_e9.Thm_DaviesMFHeis_lemma_3_22
-- name    : DaviesMFHeis.lemma_3_22
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:17:59.40756+00:00
-- url     : https://prove2.me/theorems/c4e99d2e-0adb-5501-bf8f-3e79ac2a8f33
-- title:
--   Lemma 3.22 — $\mathcal E[S^Z_{\rm tot}]\le n$ (corrected: $H=-S^2_{\rm tot}/n$)
-- statement:
--   Throughout, $n\ge 1$ qubits carry the spin-$\tfrac12$ operators $S^\alpha_i=\sigma^\alpha_i/2$ ($\alpha\in\{X,Y,Z\}$), $S^\alpha_{\rm tot}=\sum_i S^\alpha_i$ and $S^2_{\rm tot}=\sum_\alpha (S^\alpha_{\rm tot})^2$. The Hamiltonian is $H=-\frac1n S^2_{\rm tot}$, with energy $E_s=-s(s+1)/n$ on the spin-$s$ projection $\Pi_s$ (the eigenprojection of $S^2_{\rm tot}$ for $s(s+1)$), $s\in\mathcal S=\{n/2-k:\ k\in\mathbb N,\ 2k\le n\}$. The Gibbs state is $\rho=e^{-\beta H}/Z_\beta$, the KMS inner product is $\langle X,Y\rangle_\rho=\mathrm{Tr}[\rho^{1/2}X^\dagger\rho^{1/2}Y]$, and $\mathcal L_{\rm loc}$ is the Davies generator (Definition 2.5) of $H$ with the $3n$ single-site jumps $S^\alpha_i$ and the Metropolis weight $\gamma(\omega)=\min\{1,e^{-\beta\omega}\}$.
--
--   **Lemma 3.22 (Dirichlet form of $S^Z_{\rm tot}$).** For every $\beta\ge0$ and $n\ge1$,
--
--   $$\mathcal E[S^Z_{\rm tot}]=\langle S^Z_{\rm tot},-\mathcal L_{\rm loc}(S^Z_{\rm tot})\rangle_\rho\ \le\ n .$$
--
--   The constant uses the spin-$\frac12$ normalization of the jumps ($S^\alpha_i=\sigma^\alpha_i/2$).
--
--   Differences from the source:
--   - correction: H = −(1/n) Σ_{i<j} S_i·S_j (Eq. (1.1), p. 2) → H = −(1/n) S²_tot = 2·H_(1.1) − 3/4, energies −s(s+1)/n (MFHeisGibbs.Hn); reason: every computation of the paper uses the energies −s(s+1)/n: Remark 2.4 (p. 7), ρΠ_s = Z⁻¹e^{(β/n)s(s+1)}Π_s (p. 14), Z_β and π(s) in (D.8) (p. 38); by (A.16)–(A.17) (p. 29) these are the energies of 2H_(1.1) − 3/4; the shift changes neither ρ nor any Bohr frequency, while (1.1) taken literally halves every energy gap and moves the critical point from β = 2 to β = 4
-- source:
--   Basso, Bergamaschi, Lin, Ragone, Stubbs, Spectral Gap of the Davies Generator for the Mean-Field Heisenberg Model, arXiv:2607.21798v1, Lemma 3.22, p. 19

import Definitions.hex_83.hex_65.Def_DaviesMFHeis_Model

open Matrix MFHeisGibbs Set

namespace DaviesMFHeis

/-- **Lemma 3.22** (p. 19). For every `β ≥ 0`, `E[S^Z_tot] = ⟨S^Z_tot, −L_loc(S^Z_tot)⟩_ρ ≤ n`. -/
theorem lemma_3_22 (β : ℝ) (hβ : 0 ≤ β) (n : ℕ) (hn : 1 ≤ n) :
    dirichlet β (Lloc β n) (Stot n 2) ≤ n := by sorry

end DaviesMFHeis

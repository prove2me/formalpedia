-- Prove2me | Theorems.hex_a2.hex_15.Thm_DaviesMFHeis_proposition_3_19
-- name    : DaviesMFHeis.proposition_3_19
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:17:06.507777+00:00
-- url     : https://prove2.me/theorems/a21540a4-d7d2-5b1f-9ca6-e6ba44ba780e
-- title:
--   Proposition 3.19 — $\min\mathrm{spec}(-\mathcal L_{\rm loc}|_{\mathcal A^{(\ell)}})$ is increasing in $\ell\ge1$ (corrected: $H=-S^2_{\rm tot}/n$)
-- statement:
--   Throughout, $n\ge 1$ qubits carry the spin-$\tfrac12$ operators $S^\alpha_i=\sigma^\alpha_i/2$ ($\alpha\in\{X,Y,Z\}$), $S^\alpha_{\rm tot}=\sum_i S^\alpha_i$ and $S^2_{\rm tot}=\sum_\alpha (S^\alpha_{\rm tot})^2$. The Hamiltonian is $H=-\frac1n S^2_{\rm tot}$, with energy $E_s=-s(s+1)/n$ on the spin-$s$ projection $\Pi_s$ (the eigenprojection of $S^2_{\rm tot}$ for $s(s+1)$), $s\in\mathcal S=\{n/2-k:\ k\in\mathbb N,\ 2k\le n\}$. The Gibbs state is $\rho=e^{-\beta H}/Z_\beta$, the KMS inner product is $\langle X,Y\rangle_\rho=\mathrm{Tr}[\rho^{1/2}X^\dagger\rho^{1/2}Y]$, and $\mathcal L_{\rm loc}$ is the Davies generator (Definition 2.5) of $H$ with the $3n$ single-site jumps $S^\alpha_i$ and the Metropolis weight $\gamma(\omega)=\min\{1,e^{-\beta\omega}\}$.
--
--   **Proposition 3.19 (monotonicity of $-\mathcal L_{\rm loc}|_{\mathcal A^{(\ell)}}$).** For $\beta\ge0$, $n\ge1$ and $\ell'\ge\ell\ge1$,
--
--   $$\min\mathrm{spec}\big(-\mathcal L_{\rm loc}|_{\mathcal A^{(\ell')}}\big)\ \ge\ \min\mathrm{spec}\big(-\mathcal L_{\rm loc}|_{\mathcal A^{(\ell)}}\big).$$
--
--   With Proposition 3.20 this reduces the high-temperature bound to the sector $\ell=1$.
--
--   Differences from the source:
--   - correction: H = −(1/n) Σ_{i<j} S_i·S_j (Eq. (1.1), p. 2) → H = −(1/n) S²_tot = 2·H_(1.1) − 3/4, energies −s(s+1)/n (MFHeisGibbs.Hn); reason: every computation of the paper uses the energies −s(s+1)/n: Remark 2.4 (p. 7), ρΠ_s = Z⁻¹e^{(β/n)s(s+1)}Π_s (p. 14), Z_β and π(s) in (D.8) (p. 38); by (A.16)–(A.17) (p. 29) these are the energies of 2H_(1.1) − 3/4; the shift changes neither ρ nor any Bohr frequency, while (1.1) taken literally halves every energy gap and moves the critical point from β = 2 to β = 4
--   - encoding: A^(ℓ) = spin-ℓ isotypic component of comm(S_n) (Eq. (3.14)) → A^(ℓ) = comm(S_n) ∩ ker(−2L_{su(2)} − ℓ(ℓ+1)); A^(ℓ,q) adds the q-eigenspace of ad_{S^Z_tot}; reason: the Casimir −2L_{su(2)} acts as ℓ(ℓ+1) exactly on the spin-ℓ component ((A.18)–(A.21), p. 30), and ℓ ↦ ℓ(ℓ+1) is injective on ℕ
--   - encoding: min spec of the restriction → EReal infimum of the eigenvalues of −L_loc on the subspace, ⊤ on the zero space; reason: A^(ℓ') = 0 for ℓ' > n
-- source:
--   Basso, Bergamaschi, Lin, Ragone, Stubbs, Spectral Gap of the Davies Generator for the Mean-Field Heisenberg Model, arXiv:2607.21798v1, Proposition 3.19, p. 18

import Definitions.hex_83.hex_65.Def_DaviesMFHeis_Model

open Matrix MFHeisGibbs Set

namespace DaviesMFHeis

/-- **Proposition 3.19** (p. 18). `min spec(−L_loc|_{A^(ℓ')}) ≥ min spec(−L_loc|_{A^(ℓ)})` whenever
`ℓ' ≥ ℓ ≥ 1`. -/
theorem proposition_3_19 (β : ℝ) (hβ : 0 ≤ β) (n : ℕ) (hn : 1 ≤ n) (ℓ ℓ' : ℕ) (hℓ : 1 ≤ ℓ)
    (hℓℓ' : ℓ ≤ ℓ') :
    minSpecOn (Lloc β n) (Asec n ℓ) ≤ minSpecOn (Lloc β n) (Asec n ℓ') := by sorry

end DaviesMFHeis

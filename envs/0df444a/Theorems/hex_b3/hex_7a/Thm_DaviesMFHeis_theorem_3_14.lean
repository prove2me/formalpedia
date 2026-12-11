-- Prove2me | Theorems.hex_b3.hex_7a.Thm_DaviesMFHeis_theorem_3_14
-- name    : DaviesMFHeis.theorem_3_14
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:17:58.719538+00:00
-- url     : https://prove2.me/theorems/b37af81e-8955-5865-b89b-354794d6ff0e
-- title:
--   Theorem 3.14 — for $\beta<2$, the Rayleigh quotient of $-\mathcal L_{\rm loc}$ on every $\mathcal A^{(\ell)}$, $\ell\ge1$, is $\ge c(2-\beta)$ (corrected: $H=-S^2_{\rm tot}/n$)
-- statement:
--   Throughout, $n\ge 1$ qubits carry the spin-$\tfrac12$ operators $S^\alpha_i=\sigma^\alpha_i/2$ ($\alpha\in\{X,Y,Z\}$), $S^\alpha_{\rm tot}=\sum_i S^\alpha_i$ and $S^2_{\rm tot}=\sum_\alpha (S^\alpha_{\rm tot})^2$. The Hamiltonian is $H=-\frac1n S^2_{\rm tot}$, with energy $E_s=-s(s+1)/n$ on the spin-$s$ projection $\Pi_s$ (the eigenprojection of $S^2_{\rm tot}$ for $s(s+1)$), $s\in\mathcal S=\{n/2-k:\ k\in\mathbb N,\ 2k\le n\}$. The Gibbs state is $\rho=e^{-\beta H}/Z_\beta$, the KMS inner product is $\langle X,Y\rangle_\rho=\mathrm{Tr}[\rho^{1/2}X^\dagger\rho^{1/2}Y]$, and $\mathcal L_{\rm loc}$ is the Davies generator (Definition 2.5) of $H$ with the $3n$ single-site jumps $S^\alpha_i$ and the Metropolis weight $\gamma(\omega)=\min\{1,e^{-\beta\omega}\}$.
--
--   **Theorem 3.14 (high-temperature lower bound on $\mathcal A^{(\ell)}$).** There is a universal constant $c>0$ such that for every $0\le\beta<2$, every $n\ge1$, every $\ell\ge1$ and every nonzero $O\in\mathcal A^{(\ell)}$,
--
--   $$\frac{\langle O,-\mathcal L_{\rm loc}(O)\rangle_\rho}{\|O\|_\rho^2}\ \ge\ c\,(2-\beta).$$
--
--   With Theorems 3.5 and 3.9 it gives the $\Theta(1)$ lower bound of Theorem 1.1 at high temperature.
--
--   Differences from the source:
--   - reading: β < 2 → 0 ≤ β < 2; reason: the standing range β ≥ 0 of the paper
--   - correction: H = −(1/n) Σ_{i<j} S_i·S_j (Eq. (1.1), p. 2) → H = −(1/n) S²_tot = 2·H_(1.1) − 3/4, energies −s(s+1)/n (MFHeisGibbs.Hn); reason: every computation of the paper uses the energies −s(s+1)/n: Remark 2.4 (p. 7), ρΠ_s = Z⁻¹e^{(β/n)s(s+1)}Π_s (p. 14), Z_β and π(s) in (D.8) (p. 38); by (A.16)–(A.17) (p. 29) these are the energies of 2H_(1.1) − 3/4; the shift changes neither ρ nor any Bohr frequency, while (1.1) taken literally halves every energy gap and moves the critical point from β = 2 to β = 4
--   - encoding: A^(ℓ) = spin-ℓ isotypic component of comm(S_n) (Eq. (3.14)) → A^(ℓ) = comm(S_n) ∩ ker(−2L_{su(2)} − ℓ(ℓ+1)); A^(ℓ,q) adds the q-eigenspace of ad_{S^Z_tot}; reason: the Casimir −2L_{su(2)} acts as ℓ(ℓ+1) exactly on the spin-ℓ component ((A.18)–(A.21), p. 30), and ℓ ↦ ℓ(ℓ+1) is injective on ℕ
-- source:
--   Basso, Bergamaschi, Lin, Ragone, Stubbs, Spectral Gap of the Davies Generator for the Mean-Field Heisenberg Model, arXiv:2607.21798v1, Theorem 3.14, p. 16

import Definitions.hex_83.hex_65.Def_DaviesMFHeis_Model

open Matrix MFHeisGibbs Set

namespace DaviesMFHeis

/-- **Theorem 3.14** (p. 16). There is a universal `c > 0` such that for every `β ∈ [0, 2)`, `n ≥ 1`,
`ℓ ≥ 1` and nonzero `O ∈ A^(ℓ)`, `⟨O, −L_loc(O)⟩_ρ / ‖O‖²_ρ ≥ c (2 − β)`. -/
theorem theorem_3_14 :
    ∃ c > (0 : ℝ), ∀ β : ℝ, 0 ≤ β → β < 2 → ∀ n : ℕ, 1 ≤ n → ∀ ℓ : ℕ, 1 ≤ ℓ →
      ∀ O ∈ Asec n ℓ, O ≠ 0 → c * (2 - β) ≤ dirichlet β (Lloc β n) O / kmsNormSq β O := by sorry

end DaviesMFHeis

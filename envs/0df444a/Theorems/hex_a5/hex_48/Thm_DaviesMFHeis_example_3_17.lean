-- Prove2me | Theorems.hex_a5.hex_48.Thm_DaviesMFHeis_example_3_17
-- name    : DaviesMFHeis.example_3_17
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:15:18.617592+00:00
-- url     : https://prove2.me/theorems/a548e233-9a5a-5a5a-88e9-acc654c9bb94
-- title:
--   Example 3.17 — $\mathcal A^{(0,0)}=\mathcal A^{(0)}$ and $\mathcal L_{\rm loc}|_{\mathcal A^{(0)}}$ is the coarse-grained generator (corrected: $H=-S^2_{\rm tot}/n$)
-- statement:
--   Throughout, $n\ge 1$ qubits carry the spin-$\tfrac12$ operators $S^\alpha_i=\sigma^\alpha_i/2$ ($\alpha\in\{X,Y,Z\}$), $S^\alpha_{\rm tot}=\sum_i S^\alpha_i$ and $S^2_{\rm tot}=\sum_\alpha (S^\alpha_{\rm tot})^2$. The Hamiltonian is $H=-\frac1n S^2_{\rm tot}$, with energy $E_s=-s(s+1)/n$ on the spin-$s$ projection $\Pi_s$ (the eigenprojection of $S^2_{\rm tot}$ for $s(s+1)$), $s\in\mathcal S=\{n/2-k:\ k\in\mathbb N,\ 2k\le n\}$. The Gibbs state is $\rho=e^{-\beta H}/Z_\beta$, the KMS inner product is $\langle X,Y\rangle_\rho=\mathrm{Tr}[\rho^{1/2}X^\dagger\rho^{1/2}Y]$, and $\mathcal L_{\rm loc}$ is the Davies generator (Definition 2.5) of $H$ with the $3n$ single-site jumps $S^\alpha_i$ and the Metropolis weight $\gamma(\omega)=\min\{1,e^{-\beta\omega}\}$.
--
--   **Example 3.17.** For $\beta\ge0$, $n\ge1$: for $\ell=0$ the only valid $q$ is $0$ ($\mathcal A^{(0,q)}=\{0\}$ for $q\ne0$) and $\mathcal A^{(0,0)}=\mathcal A^{(0)}$; on the basis $\{\Pi_s\}$ of $\mathcal A^{(0)}$,
--
--   $$\mathcal L_{\rm loc}(\Pi_s)=\sum_{s'\in\mathcal S}L_{s,s'}\,\Pi_{s'}\qquad(s\in\mathcal S),$$
--
--   with $L_{s,s'}$ the coarse-grained Pauli master equation generator of Eq. (3.23).
--
--   Differences from the source:
--   - correction: H = −(1/n) Σ_{i<j} S_i·S_j (Eq. (1.1), p. 2) → H = −(1/n) S²_tot = 2·H_(1.1) − 3/4, energies −s(s+1)/n (MFHeisGibbs.Hn); reason: every computation of the paper uses the energies −s(s+1)/n: Remark 2.4 (p. 7), ρΠ_s = Z⁻¹e^{(β/n)s(s+1)}Π_s (p. 14), Z_β and π(s) in (D.8) (p. 38); by (A.16)–(A.17) (p. 29) these are the energies of 2H_(1.1) − 3/4; the shift changes neither ρ nor any Bohr frequency, while (1.1) taken literally halves every energy gap and moves the critical point from β = 2 to β = 4
--   - encoding: A^(ℓ) = spin-ℓ isotypic component of comm(S_n) (Eq. (3.14)) → A^(ℓ) = comm(S_n) ∩ ker(−2L_{su(2)} − ℓ(ℓ+1)); A^(ℓ,q) adds the q-eigenspace of ad_{S^Z_tot}; reason: the Casimir −2L_{su(2)} acts as ℓ(ℓ+1) exactly on the spin-ℓ component ((A.18)–(A.21), p. 30), and ℓ ↦ ℓ(ℓ+1) is injective on ℕ
-- source:
--   Basso, Bergamaschi, Lin, Ragone, Stubbs, Spectral Gap of the Davies Generator for the Mean-Field Heisenberg Model, arXiv:2607.21798v1, Example 3.17, p. 17

import Definitions.hex_83.hex_65.Def_DaviesMFHeis_Model

open Matrix MFHeisGibbs Set

namespace DaviesMFHeis

/-- **Example 3.17** (p. 17). For `ℓ = 0` the only valid `q` is `0` and `A^(0,0) = A^(0)`; on the
basis `{Π_s}`, `L_loc|_{A^(0)}` is the coarse-grained generator: `L_loc(Π_s) = ∑_{s'} L_{s,s'} Π_{s'}`. -/
theorem example_3_17 (β : ℝ) (hβ : 0 ≤ β) (n : ℕ) (hn : 1 ≤ n) :
    Asec2 n 0 0 = Asec n 0 ∧ (∀ q : ℤ, q ≠ 0 → Asec2 n 0 q = ⊥) ∧
    ∀ s ∈ spins n, Lloc β n (Pi n s) = ∑ s' ∈ spins n, Lcg β n s s' • Pi n s' := by sorry

end DaviesMFHeis

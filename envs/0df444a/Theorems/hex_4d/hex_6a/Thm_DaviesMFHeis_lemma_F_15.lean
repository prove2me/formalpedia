-- Prove2me | Theorems.hex_4d.hex_6a.Thm_DaviesMFHeis_lemma_F_15
-- name    : DaviesMFHeis.lemma_F_15
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:17:18.246856+00:00
-- url     : https://prove2.me/theorems/4d6a3af2-4a70-5b34-9f99-47c8de49e60c
-- title:
--   Lemma F.15 — $\mathrm{Var}_\rho[O]=\|O\|_\rho^2=\frac13\mathbb E_{s\sim\pi}[s(s+1)|o_s|^2]$ on $\mathcal A^{(1,0)}$ (corrected: $H=-S^2_{\rm tot}/n$)
-- statement:
--   Throughout, $n\ge 1$ qubits carry the spin-$\tfrac12$ operators $S^\alpha_i=\sigma^\alpha_i/2$ ($\alpha\in\{X,Y,Z\}$), $S^\alpha_{\rm tot}=\sum_i S^\alpha_i$ and $S^2_{\rm tot}=\sum_\alpha (S^\alpha_{\rm tot})^2$. The Hamiltonian is $H=-\frac1n S^2_{\rm tot}$, with energy $E_s=-s(s+1)/n$ on the spin-$s$ projection $\Pi_s$ (the eigenprojection of $S^2_{\rm tot}$ for $s(s+1)$), $s\in\mathcal S=\{n/2-k:\ k\in\mathbb N,\ 2k\le n\}$. The Gibbs state is $\rho=e^{-\beta H}/Z_\beta$, the KMS inner product is $\langle X,Y\rangle_\rho=\mathrm{Tr}[\rho^{1/2}X^\dagger\rho^{1/2}Y]$, and $\mathcal L_{\rm loc}$ is the Davies generator (Definition 2.5) of $H$ with the $3n$ single-site jumps $S^\alpha_i$ and the Metropolis weight $\gamma(\omega)=\min\{1,e^{-\beta\omega}\}$.
--
--   **Lemma F.15 (the variance of $\mathcal A^{(1,0)}$).** For $\beta\ge0$, $n\ge1$ and coefficients $(o_s)_{s\in\mathcal S}$, let $O=S^Z_{\rm tot}\sum_s o_s\Pi_s\in\mathcal A^{(1,0)}$. Then
--
--   $$\mathrm{Var}_\rho[O]=\|O\|_\rho^2=\frac13\sum_{s\in\mathcal S}\pi(s)\,s(s+1)\,|o_s|^2,\qquad \pi(s)=\mathrm{Tr}[\Pi_s\rho].$$
--
--   Differences from the source:
--   - correction: H = −(1/n) Σ_{i<j} S_i·S_j (Eq. (1.1), p. 2) → H = −(1/n) S²_tot = 2·H_(1.1) − 3/4, energies −s(s+1)/n (MFHeisGibbs.Hn); reason: every computation of the paper uses the energies −s(s+1)/n: Remark 2.4 (p. 7), ρΠ_s = Z⁻¹e^{(β/n)s(s+1)}Π_s (p. 14), Z_β and π(s) in (D.8) (p. 38); by (A.16)–(A.17) (p. 29) these are the energies of 2H_(1.1) − 3/4; the shift changes neither ρ nor any Bohr frequency, while (1.1) taken literally halves every energy gap and moves the critical point from β = 2 to β = 4
--   - encoding: O ∈ A^(1,0) given by its coefficients {o_s} (Eq. (F.49)) → O = S^Z_tot Σ_{s∈S} o_s Π_s for an arbitrary family o; reason: every element of A^(1,0) has this form (Eq. (3.43)); the s = 0 term vanishes
-- source:
--   Basso, Bergamaschi, Lin, Ragone, Stubbs, Spectral Gap of the Davies Generator for the Mean-Field Heisenberg Model, arXiv:2607.21798v1, Lemma F.15, p. 60

import Definitions.hex_83.hex_65.Def_DaviesMFHeis_Model

open Matrix MFHeisGibbs Set

namespace DaviesMFHeis

/-- **Lemma F.15** (p. 60). For `O = S^Z_tot ∑_s o_s Π_s ∈ A^(1,0)`,
`Var_ρ[O] = ‖O‖²_ρ = (1/3) E_{s∼π}[s(s+1) |o_s|²]`, `π(s) = Tr[Π_s ρ]`. -/
theorem lemma_F_15 (β : ℝ) (hβ : 0 ≤ β) (n : ℕ) (hn : 1 ≤ n) (o : ℝ → ℂ) :
    gibbsVar β (Stot n 2 * ∑ s ∈ spins n, o s • Pi n s) =
        kmsNormSq β (Stot n 2 * ∑ s ∈ spins n, o s • Pi n s) ∧
    kmsNormSq β (Stot n 2 * ∑ s ∈ spins n, o s • Pi n s) =
      1 / 3 * ∑ s ∈ spins n, piS β n s * (s * (s + 1)) * ‖o s‖ ^ 2 := by sorry

end DaviesMFHeis

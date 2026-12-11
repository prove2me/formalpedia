-- Prove2me | Theorems.hex_8a.hex_50.Thm_DaviesMFHeis_lemma_F_16
-- name    : DaviesMFHeis.lemma_F_16
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:17:31.077212+00:00
-- url     : https://prove2.me/theorems/8a50409b-21a4-59e6-ae79-8be7a64eed15
-- title:
--   Lemma F.16 — Dirichlet-form lower bound on $\mathcal A^{(1,0)}$: $\ge nc_2e^{-c_1\beta}\mathbb E_\pi[|o_s|^2+|o_s-o_{s-1}|^2(s^2-1)]$ (corrected: $H=-S^2_{\rm tot}/n$)
-- statement:
--   Throughout, $n\ge 1$ qubits carry the spin-$\tfrac12$ operators $S^\alpha_i=\sigma^\alpha_i/2$ ($\alpha\in\{X,Y,Z\}$), $S^\alpha_{\rm tot}=\sum_i S^\alpha_i$ and $S^2_{\rm tot}=\sum_\alpha (S^\alpha_{\rm tot})^2$. The Hamiltonian is $H=-\frac1n S^2_{\rm tot}$, with energy $E_s=-s(s+1)/n$ on the spin-$s$ projection $\Pi_s$ (the eigenprojection of $S^2_{\rm tot}$ for $s(s+1)$), $s\in\mathcal S=\{n/2-k:\ k\in\mathbb N,\ 2k\le n\}$. The Gibbs state is $\rho=e^{-\beta H}/Z_\beta$, the KMS inner product is $\langle X,Y\rangle_\rho=\mathrm{Tr}[\rho^{1/2}X^\dagger\rho^{1/2}Y]$, and $\mathcal L_{\rm loc}$ is the Davies generator (Definition 2.5) of $H$ with the $3n$ single-site jumps $S^\alpha_i$ and the Metropolis weight $\gamma(\omega)=\min\{1,e^{-\beta\omega}\}$.
--
--   **Lemma F.16 (the Dirichlet form of $\mathcal A^{(1,0)}$).** There are universal constants $c_1\in\mathbb R$ and $c_2>0$ such that for every $\beta\ge0$, $n\ge1$ and coefficients $(o_s)$ with $o_0=0$, the observable $O=S^Z_{\rm tot}\sum_so_s\Pi_s$ satisfies
--
--   $$\langle O,-\mathcal L_{\rm loc}(O)\rangle_\rho\ \ge\ n\,c_2\,e^{-c_1\beta}\sum_{s\in\mathcal S}\pi(s)\Big(|o_s|^2+|o_s-o_{s-1}|^2(s^2-1)\Big),$$
--
--   where $o_{s-1}:=0$ when $s-1\notin\mathcal S$.
--
--   Differences from the source:
--   - reading: c₁, c₂ ∈ ℝ universal constants → c₁ ∈ ℝ, c₂ > 0; reason: with c₂ ≤ 0 the bound is empty; the proof (F.55)–(F.61) gives positive factors 1/36, 1/45 times e^{−c₁β}
--   - reading: 'WLOG we assume o_0 = 0'; missing boundary coefficients set to 0 (p. 61) → hypothesis o_0 = 0, and o_{s−1} := 0 for s − 1 ∉ S; reason: o_0 multiplies S^Z_tot Π_0 = 0, so it does not change O; the right-hand side would otherwise depend on it
--   - correction: H = −(1/n) Σ_{i<j} S_i·S_j (Eq. (1.1), p. 2) → H = −(1/n) S²_tot = 2·H_(1.1) − 3/4, energies −s(s+1)/n (MFHeisGibbs.Hn); reason: every computation of the paper uses the energies −s(s+1)/n: Remark 2.4 (p. 7), ρΠ_s = Z⁻¹e^{(β/n)s(s+1)}Π_s (p. 14), Z_β and π(s) in (D.8) (p. 38); by (A.16)–(A.17) (p. 29) these are the energies of 2H_(1.1) − 3/4; the shift changes neither ρ nor any Bohr frequency, while (1.1) taken literally halves every energy gap and moves the critical point from β = 2 to β = 4
-- source:
--   Basso, Bergamaschi, Lin, Ragone, Stubbs, Spectral Gap of the Davies Generator for the Mean-Field Heisenberg Model, arXiv:2607.21798v1, Lemma F.16, p. 60

import Definitions.hex_83.hex_65.Def_DaviesMFHeis_Model

open Matrix MFHeisGibbs Set

namespace DaviesMFHeis

open Classical in
/-- **Lemma F.16** (p. 60). There are universal constants `c₁ ∈ ℝ`, `c₂ > 0` such that for all
`β ≥ 0`, `n ≥ 1` and `O = S^Z_tot ∑_s o_s Π_s ∈ A^(1,0)` with `o_0 = 0`,
`⟨O, −L_loc(O)⟩_ρ ≥ n c₂ e^{−c₁β} E_{s∼π}[|o_s|² + |o_s − o_{s−1}|² (s² − 1)]`, where `o_{s−1} := 0`
when `s − 1 ∉ S`. -/
theorem lemma_F_16 :
    ∃ c₁ : ℝ, ∃ c₂ > (0 : ℝ), ∀ β : ℝ, 0 ≤ β → ∀ n : ℕ, 1 ≤ n → ∀ o : ℝ → ℂ, o 0 = 0 →
      n * c₂ * Real.exp (-(c₁ * β)) *
          ∑ s ∈ spins n, piS β n s * (‖o s‖ ^ 2 +
            ‖o s - (if s - 1 ∈ spins n then o (s - 1) else 0)‖ ^ 2 * (s ^ 2 - 1)) ≤
        dirichlet β (Lloc β n) (Stot n 2 * ∑ s ∈ spins n, o s • Pi n s) := by sorry

end DaviesMFHeis

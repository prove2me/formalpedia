-- Prove2me | Theorems.hex_8c.hex_be.Thm_DaviesMFHeis_proposition_E_3
-- name    : DaviesMFHeis.proposition_E_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:16:21.546915+00:00
-- url     : https://prove2.me/theorems/8cbee83a-c763-5d54-9f60-96f9e70849fa
-- title:
--   Proposition E.3 — $\langle O,-\mathcal L_{S_n}O\rangle_\rho\le c_1de^{c_2\beta}\langle O,-\mathcal L_{\rm loc}O\rangle_\rho$ for $d$-regular $G$ (corrected: $H=-S^2_{\rm tot}/n$)
-- statement:
--   Throughout, $n\ge 1$ qubits carry the spin-$\tfrac12$ operators $S^\alpha_i=\sigma^\alpha_i/2$ ($\alpha\in\{X,Y,Z\}$), $S^\alpha_{\rm tot}=\sum_i S^\alpha_i$ and $S^2_{\rm tot}=\sum_\alpha (S^\alpha_{\rm tot})^2$. The Hamiltonian is $H=-\frac1n S^2_{\rm tot}$, with energy $E_s=-s(s+1)/n$ on the spin-$s$ projection $\Pi_s$ (the eigenprojection of $S^2_{\rm tot}$ for $s(s+1)$), $s\in\mathcal S=\{n/2-k:\ k\in\mathbb N,\ 2k\le n\}$. The Gibbs state is $\rho=e^{-\beta H}/Z_\beta$, the KMS inner product is $\langle X,Y\rangle_\rho=\mathrm{Tr}[\rho^{1/2}X^\dagger\rho^{1/2}Y]$, and $\mathcal L_{\rm loc}$ is the Davies generator (Definition 2.5) of $H$ with the $3n$ single-site jumps $S^\alpha_i$ and the Metropolis weight $\gamma(\omega)=\min\{1,e^{-\beta\omega}\}$.
--
--   **Proposition E.3 (Proposition 3.8, restated).** There are universal constants $c_1,c_2>0$ such that for every $\beta\ge0$, every $n\ge1$, every $d$ and every $d$-regular graph $G$ on $[n]$, with $\mathcal L_{S_n}$ the Davies generator of the transpositions $\{\mathrm{SWAP}_{uv}\}_{(u,v)\in G}$ (Eq. (3.19)), and every $O$:
--
--   $$\langle O,-\mathcal L_{S_n}(O)\rangle_\rho\ \le\ c_1\,d\,e^{c_2\beta}\,\langle O,-\mathcal L_{\rm loc}(O)\rangle_\rho .$$
--
--   Differences from the source:
--   - reading: β ∈ R⁺ → β ≥ 0; reason: the standing range of the paper (Theorem 1.1: 'Fix an inverse temperature β ≥ 0'); the statement at β = 0 is included
--   - correction: H = −(1/n) Σ_{i<j} S_i·S_j (Eq. (1.1), p. 2) → H = −(1/n) S²_tot = 2·H_(1.1) − 3/4, energies −s(s+1)/n (MFHeisGibbs.Hn); reason: every computation of the paper uses the energies −s(s+1)/n: Remark 2.4 (p. 7), ρΠ_s = Z⁻¹e^{(β/n)s(s+1)}Π_s (p. 14), Z_β and π(s) in (D.8) (p. 38); by (A.16)–(A.17) (p. 29) these are the energies of 2H_(1.1) − 3/4; the shift changes neither ρ nor any Bohr frequency, while (1.1) taken literally halves every energy gap and moves the critical point from β = 2 to β = 4
-- source:
--   Basso, Bergamaschi, Lin, Ragone, Stubbs, Spectral Gap of the Davies Generator for the Mean-Field Heisenberg Model, arXiv:2607.21798v1, Proposition E.3, p. 51

import Definitions.hex_83.hex_65.Def_DaviesMFHeis_Model

open Matrix MFHeisGibbs Set

namespace DaviesMFHeis

/-- **Proposition E.3** (p. 51). There are universal constants `c₁, c₂ > 0` such that for every
`β ≥ 0`, every `d`-regular graph `G` on the `n` sites and every `O`,
`⟨O, −L_{S_n}(O)⟩_ρ ≤ c₁ d e^{c₂β} ⟨O, −L_loc(O)⟩_ρ`. -/
theorem proposition_E_3 :
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∀ β : ℝ, 0 ≤ β → ∀ n : ℕ, 1 ≤ n → ∀ d : ℕ,
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.IsRegularOfDegree d →
        ∀ O : Op n, dirichlet β (LSn G) O ≤
          c₁ * d * Real.exp (c₂ * β) * dirichlet β (Lloc β n) O := by sorry

end DaviesMFHeis

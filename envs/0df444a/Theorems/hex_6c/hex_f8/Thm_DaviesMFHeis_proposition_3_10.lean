-- Prove2me | Theorems.hex_6c.hex_f8.Thm_DaviesMFHeis_proposition_3_10
-- name    : DaviesMFHeis.proposition_3_10
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:15:17.613542+00:00
-- url     : https://prove2.me/theorems/6cf8d5fe-8892-50e8-a05e-a19adcaa300b
-- title:
--   Proposition 3.10 — the coarse-grained generator is a birth–death chain with explicit rates (corrected: printed rates are the transpose of (3.23); $H=-S^2_{\rm tot}/n$)
-- statement:
--   Throughout, $n\ge 1$ qubits carry the spin-$\tfrac12$ operators $S^\alpha_i=\sigma^\alpha_i/2$ ($\alpha\in\{X,Y,Z\}$), $S^\alpha_{\rm tot}=\sum_i S^\alpha_i$ and $S^2_{\rm tot}=\sum_\alpha (S^\alpha_{\rm tot})^2$. The Hamiltonian is $H=-\frac1n S^2_{\rm tot}$, with energy $E_s=-s(s+1)/n$ on the spin-$s$ projection $\Pi_s$ (the eigenprojection of $S^2_{\rm tot}$ for $s(s+1)$), $s\in\mathcal S=\{n/2-k:\ k\in\mathbb N,\ 2k\le n\}$. The Gibbs state is $\rho=e^{-\beta H}/Z_\beta$, the KMS inner product is $\langle X,Y\rangle_\rho=\mathrm{Tr}[\rho^{1/2}X^\dagger\rho^{1/2}Y]$, and $\mathcal L_{\rm loc}$ is the Davies generator (Definition 2.5) of $H$ with the $3n$ single-site jumps $S^\alpha_i$ and the Metropolis weight $\gamma(\omega)=\min\{1,e^{-\beta\omega}\}$.
--
--   **Proposition 3.10 ($L$ is a birth–death chain), corrected.** For $\beta\ge0$, $n\ge1$, let $L_{s,s'}=\mathrm{Tr}[\Pi_{s'}\mathcal L_{\rm loc}(\Pi_s)]/\mathrm{Tr}[\Pi_{s'}]$ ($s,s'\in\mathcal S$, Eq. (3.23)), so that $\mathcal L_{\rm loc}(\Pi_s)=\sum_{s'}L_{s,s'}\Pi_{s'}$. With $\gamma(\omega)=\min\{1,e^{-\beta\omega}\}$ and $s'\in\mathcal S$:
--
--   $$L_{s'+1,s'}=\gamma\Big(-\frac{2s'+2}{n}\Big)\frac{2s'+3}{2s'+1}\cdot\frac{n-2s'}{4},\qquad L_{s'-1,s'}=\gamma\Big(\frac{2s'}{n}\Big)\frac{2s'-1}{2s'+1}\cdot\frac{n+2s'+2}{4},$$
--
--   $$L_{s',s'}=-L_{s'+1,s'}-L_{s'-1,s'}$$
--
--   (a term whose spin $s'\pm1$ is not in $\mathcal S$ is $0$), and $L_{s,s'}=0$ for $|s-s'|>1$.
--
--   The chain is then analysed by Cheeger's inequality (Proposition D.1, Corollary D.3).
--
--   Differences from the source:
--   - correction: L_{s,s+1} = γ(−(2s+2)/n)(2s+3)/(2s+1)(n−2s)/4 and L_{s,s−1} = γ(2s/n)(2s−1)/(2s+1)(n+2s+2)/4 (Eq. (3.25)) → the same expressions for the transposed entries L_{s+1,s} and L_{s−1,s} of (3.23); the diagonal −L_{s+1,s} − L_{s−1,s} as printed; reason: with (3.23), (C.15) and (C.27) the entries are L_{s,s'} = γ(E_s − E_{s'}) c_{s,s'}; at n = 2, β = 0 (3.23) gives L_{0,1} = Tr[Π_1 L_loc(Π_0)]/Tr Π_1 = 1/2 and L_{1,0} = 3/2, while (3.25) gives L_{0,1} = 3/2 and L_{1,0} = 1/2; the corrected formulas agree with direct computation for n = 2,…,6 and β ∈ {0, 1.3, 2, 3.7} (DISPROOF.md)
--   - correction: H = −(1/n) Σ_{i<j} S_i·S_j (Eq. (1.1), p. 2) → H = −(1/n) S²_tot = 2·H_(1.1) − 3/4, energies −s(s+1)/n (MFHeisGibbs.Hn); reason: every computation of the paper uses the energies −s(s+1)/n: Remark 2.4 (p. 7), ρΠ_s = Z⁻¹e^{(β/n)s(s+1)}Π_s (p. 14), Z_β and π(s) in (D.8) (p. 38); by (A.16)–(A.17) (p. 29) these are the energies of 2H_(1.1) − 3/4; the shift changes neither ρ nor any Bohr frequency, while (1.1) taken literally halves every energy gap and moves the critical point from β = 2 to β = 4
-- source:
--   Basso, Bergamaschi, Lin, Ragone, Stubbs, Spectral Gap of the Davies Generator for the Mean-Field Heisenberg Model, arXiv:2607.21798v1, Proposition 3.10, p. 14

import Definitions.hex_83.hex_65.Def_DaviesMFHeis_Model

open Matrix MFHeisGibbs Set

namespace DaviesMFHeis

open Classical in
/-- **Proposition 3.10** (p. 14), corrected (the printed off-diagonal entries are those of the
transpose of (3.23)). With `γ = γ_M`, for `s' ∈ S`:
`L_{s'+1,s'} = γ(−(2s'+2)/n) (2s'+3)/(2s'+1) (n−2s')/4`,
`L_{s'−1,s'} = γ(2s'/n) (2s'−1)/(2s'+1) (n+2s'+2)/4`,
`L_{s',s'} = −L_{s'+1,s'} − L_{s'−1,s'}` (a term whose spin is not in `S` is `0`), and `L_{s,s'} = 0`
otherwise. -/
theorem proposition_3_10 (β : ℝ) (hβ : 0 ≤ β) (n : ℕ) (hn : 1 ≤ n) (s s' : ℝ)
    (hs : s ∈ spins n) (hs' : s' ∈ spins n) :
    let up : ℝ → ℝ := fun t =>
      metropolis β (-(2 * t + 2) / n) * ((2 * t + 3) / (2 * t + 1)) * ((n - 2 * t) / 4)
    let down : ℝ → ℝ := fun t =>
      metropolis β (2 * t / n) * ((2 * t - 1) / (2 * t + 1)) * ((n + 2 * t + 2) / 4)
    (s = s' + 1 → Lcg β n s s' = (up s' : ℂ)) ∧
    (s = s' - 1 → Lcg β n s s' = (down s' : ℂ)) ∧
    (s = s' → Lcg β n s s' =
      -(((if s' + 1 ∈ spins n then up s' else 0 : ℝ) : ℂ)) -
        (((if s' - 1 ∈ spins n then down s' else 0 : ℝ) : ℂ))) ∧
    (s ≠ s' + 1 → s ≠ s' - 1 → s ≠ s' → Lcg β n s s' = 0) := by sorry

end DaviesMFHeis

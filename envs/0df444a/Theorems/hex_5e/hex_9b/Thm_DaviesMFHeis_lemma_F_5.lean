-- Prove2me | Theorems.hex_5e.hex_9b.Thm_DaviesMFHeis_lemma_F_5
-- name    : DaviesMFHeis.lemma_F_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:16:54.905725+00:00
-- url     : https://prove2.me/theorems/5e9b0cf8-4447-5499-92f1-7be118c1aca2
-- title:
--   Lemma F.5 — $-\mathcal L_{\rm loc}$ and $\mathcal T$ act tridiagonally on $\{T_{s,\ell,q}\}$ with $q$-independent coefficients (corrected: $H=-S^2_{\rm tot}/n$)
-- statement:
--   Throughout, $n\ge 1$ qubits carry the spin-$\tfrac12$ operators $S^\alpha_i=\sigma^\alpha_i/2$ ($\alpha\in\{X,Y,Z\}$), $S^\alpha_{\rm tot}=\sum_i S^\alpha_i$ and $S^2_{\rm tot}=\sum_\alpha (S^\alpha_{\rm tot})^2$. The Hamiltonian is $H=-\frac1n S^2_{\rm tot}$, with energy $E_s=-s(s+1)/n$ on the spin-$s$ projection $\Pi_s$ (the eigenprojection of $S^2_{\rm tot}$ for $s(s+1)$), $s\in\mathcal S=\{n/2-k:\ k\in\mathbb N,\ 2k\le n\}$. The Gibbs state is $\rho=e^{-\beta H}/Z_\beta$, the KMS inner product is $\langle X,Y\rangle_\rho=\mathrm{Tr}[\rho^{1/2}X^\dagger\rho^{1/2}Y]$, and $\mathcal L_{\rm loc}$ is the Davies generator (Definition 2.5) of $H$ with the $3n$ single-site jumps $S^\alpha_i$ and the Metropolis weight $\gamma(\omega)=\min\{1,e^{-\beta\omega}\}$.
--
--   **Lemma F.5 ($\mathcal L_{\rm loc}|_{\mathcal A^{(\ell,q)}}$ is tridiagonal).** For $\beta\ge0$, $n\ge1$ and every admissible $(s,\ell,q)$,
--
--   $$-\mathcal L_{\rm loc}(T_{s,\ell,q})=d^{(\ell)}_{s,s}T_{s,\ell,q}+d^{(\ell)}_{s,s+1}T_{s+1,\ell,q}+d^{(\ell)}_{s,s-1}T_{s-1,\ell,q}$$
--
--   (terms whose spin is not admissible omitted), where the coefficients $d^{(\ell)}_{s,s'}=\mathrm{Tr}[T_{s',\ell,0}^\dagger(-\mathcal L_{\rm loc})(T_{s,\ell,0})]$ depend on $s,s',\ell$ but not on $q$. The same holds for the Pauli twirl $\mathcal T$ with coefficients $dt^{(\ell)}_{s,s'}=\mathrm{Tr}[T_{s',\ell,0}^\dagger\mathcal T(T_{s,\ell,0})]$.
--
--   Differences from the source:
--   - encoding: 'coefficients depending on s and ℓ, but not on q' → the coefficients are read at q = 0 and the expansion is asserted for every admissible q; reason: q = 0 is admissible for every ℓ; the expansion at every q with the q = 0 coefficients is exactly q-independence
--   - encoding: T_{s,ℓ,q} by its matrix elements in a standard basis |s,m,r⟩ (Definition F.2) → T_{s,ℓ,q} built from E^{(s)}_{m₁m₂} = (S⁻_tot)^{s−m₁} P_{s,s} (S⁺_tot)^{s−m₂}/(ν_{s−m₁}ν_{s−m₂}) = Σ_r |s,m₁,r⟩⟨s,m₂,r|, Condon–Shortley Clebsch–Gordan coefficients by Racah's formula; reason: this is the same operator for every standard basis satisfying (A.5), so no basis has to be chosen
--   - encoding: phase (−1)^{m₁} in (F.4) → phase (−1)^{s−m₁}; reason: the printed power is undefined for half-integer m₁ (odd n); the two differ by the factor (−1)^s, constant on each spin block, which changes neither the eigen-relations, the spans nor the orthonormality
--   - correction: H = −(1/n) Σ_{i<j} S_i·S_j (Eq. (1.1), p. 2) → H = −(1/n) S²_tot = 2·H_(1.1) − 3/4, energies −s(s+1)/n (MFHeisGibbs.Hn); reason: every computation of the paper uses the energies −s(s+1)/n: Remark 2.4 (p. 7), ρΠ_s = Z⁻¹e^{(β/n)s(s+1)}Π_s (p. 14), Z_β and π(s) in (D.8) (p. 38); by (A.16)–(A.17) (p. 29) these are the energies of 2H_(1.1) − 3/4; the shift changes neither ρ nor any Bohr frequency, while (1.1) taken literally halves every energy gap and moves the critical point from β = 2 to β = 4
-- source:
--   Basso, Bergamaschi, Lin, Ragone, Stubbs, Spectral Gap of the Davies Generator for the Mean-Field Heisenberg Model, arXiv:2607.21798v1, Lemma F.5, p. 55

import Definitions.hex_84.hex_4b.Def_DaviesMFHeis_Tensors

open Matrix MFHeisGibbs Set

namespace DaviesMFHeis

open Classical in
/-- **Lemma F.5** (p. 55). On the basis `{T_{s,ℓ,q}}` of `A^(ℓ,q)`, `−L_loc` acts tridiagonally,
`−L_loc(T_{s,ℓ,q}) = d^(ℓ)_{s,s} T_{s,ℓ,q} + d^(ℓ)_{s,s+1} T_{s+1,ℓ,q} + d^(ℓ)_{s,s−1} T_{s−1,ℓ,q}`
(terms with an inadmissible spin omitted), with coefficients `d^(ℓ)_{s,s'}` that do not depend on `q`;
the same holds for the Pauli twirl `T` with coefficients `dt^(ℓ)_{s,s'}`. -/
theorem lemma_F_5 (β : ℝ) (hβ : 0 ≤ β) (n : ℕ) (hn : 1 ≤ n) (s : ℝ) (ℓ : ℕ) (q : ℤ)
    (h : ValidLabel n s ℓ q) :
    -(Lloc β n (Tsph n s ℓ q)) =
      ∑ s' ∈ (spins n).filter (fun s' => (ℓ : ℝ) ≤ 2 * s' ∧ |s' - s| ≤ 1),
        dcoef β n ℓ s s' • Tsph n s' ℓ q ∧
    pauliTwirl n (Tsph n s ℓ q) =
      ∑ s' ∈ (spins n).filter (fun s' => (ℓ : ℝ) ≤ 2 * s' ∧ |s' - s| ≤ 1),
        dtcoef n ℓ s s' • Tsph n s' ℓ q := by sorry

end DaviesMFHeis

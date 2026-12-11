-- Prove2me | Theorems.hex_7d.hex_f9.Thm_DaviesMFHeis_lemma_F_8
-- name    : DaviesMFHeis.lemma_F_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:16:45.283189+00:00
-- url     : https://prove2.me/theorems/7df9eeb3-2c67-5e48-9165-0e4fc910ad21
-- title:
--   Lemma F.8 — the $d^{(\ell)}_{s,s'}$ are real, off-diagonal ones are $\le0$, and they increase in $\ell$ (corrected: phase $(-1)^{s-m_1}$; $H=-S^2_{\rm tot}/n$)
-- statement:
--   Throughout, $n\ge 1$ qubits carry the spin-$\tfrac12$ operators $S^\alpha_i=\sigma^\alpha_i/2$ ($\alpha\in\{X,Y,Z\}$), $S^\alpha_{\rm tot}=\sum_i S^\alpha_i$ and $S^2_{\rm tot}=\sum_\alpha (S^\alpha_{\rm tot})^2$. The Hamiltonian is $H=-\frac1n S^2_{\rm tot}$, with energy $E_s=-s(s+1)/n$ on the spin-$s$ projection $\Pi_s$ (the eigenprojection of $S^2_{\rm tot}$ for $s(s+1)$), $s\in\mathcal S=\{n/2-k:\ k\in\mathbb N,\ 2k\le n\}$. The Gibbs state is $\rho=e^{-\beta H}/Z_\beta$, the KMS inner product is $\langle X,Y\rangle_\rho=\mathrm{Tr}[\rho^{1/2}X^\dagger\rho^{1/2}Y]$, and $\mathcal L_{\rm loc}$ is the Davies generator (Definition 2.5) of $H$ with the $3n$ single-site jumps $S^\alpha_i$ and the Metropolis weight $\gamma(\omega)=\min\{1,e^{-\beta\omega}\}$.
--
--   **Lemma F.8 (monotonicity of transition coefficients).** For $\beta\ge0$, $n\ge1$, the coefficients $d^{(\ell)}_{s,s'}$ of Lemma F.5 satisfy:
--
--   1. for every $\ell$ and spins $s,s'\ge\ell/2$: $d^{(\ell)}_{s,s'}\in\mathbb R$, and $d^{(\ell)}_{s,s'}\le0$ if $s'\ne s$;
--   2. for every $\ell$ and spins $s,s'\ge(\ell+1)/2$: $d^{(\ell)}_{s,s'}\le d^{(\ell+1)}_{s,s'}$.
--
--   It is the input of the monotonicity of the minimal eigenvalue in $\ell$ (Proposition F.7).
--
--   Differences from the source:
--   - correction: phase (−1)^{m₁} in the matrix elements (F.4) of T_{s,ℓ,q} → phase (−1)^{s−m₁}; reason: with (−1)^{m₁} the off-diagonal coefficients are non-negative, not non-positive: at n = 2, β = 0, T_{1,0,0} = −Π_1/√3 and d^(0)_{0,1} = Tr[T_{1,0,0}†(−L_loc)(Π_0)] = +√3/2 > 0; for odd n, (−1)^{m₁} is undefined. With (−1)^{s−m₁} (T_{s,0,0} = Π_s/√dim Π_s) d^(0)_{s,s±1} = −L_{s,s±1}√(dim Π_{s±1}/dim Π_s) ≤ 0, and all clauses hold numerically for n = 2,…,5, ℓ ≤ n
--   - reading: 'monotonically increasing in ℓ (for valid spins s ≥ ℓ/2)' → d^ℓ_{s,s'} ≤ d^{ℓ+1}_{s,s'} whenever both are defined (s, s' ≥ (ℓ+1)/2); reason: footnote 18; the comparison is between consecutive ℓ on the spins valid for both
--   - encoding: T_{s,ℓ,q} by its matrix elements in a standard basis |s,m,r⟩ (Definition F.2) → T_{s,ℓ,q} built from E^{(s)}_{m₁m₂} = (S⁻_tot)^{s−m₁} P_{s,s} (S⁺_tot)^{s−m₂}/(ν_{s−m₁}ν_{s−m₂}) = Σ_r |s,m₁,r⟩⟨s,m₂,r|, Condon–Shortley Clebsch–Gordan coefficients by Racah's formula; reason: this is the same operator for every standard basis satisfying (A.5), so no basis has to be chosen
--   - correction: H = −(1/n) Σ_{i<j} S_i·S_j (Eq. (1.1), p. 2) → H = −(1/n) S²_tot = 2·H_(1.1) − 3/4, energies −s(s+1)/n (MFHeisGibbs.Hn); reason: every computation of the paper uses the energies −s(s+1)/n: Remark 2.4 (p. 7), ρΠ_s = Z⁻¹e^{(β/n)s(s+1)}Π_s (p. 14), Z_β and π(s) in (D.8) (p. 38); by (A.16)–(A.17) (p. 29) these are the energies of 2H_(1.1) − 3/4; the shift changes neither ρ nor any Bohr frequency, while (1.1) taken literally halves every energy gap and moves the critical point from β = 2 to β = 4
-- source:
--   Basso, Bergamaschi, Lin, Ragone, Stubbs, Spectral Gap of the Davies Generator for the Mean-Field Heisenberg Model, arXiv:2607.21798v1, Lemma F.8, p. 55

import Definitions.hex_84.hex_4b.Def_DaviesMFHeis_Tensors

open Matrix MFHeisGibbs Set

namespace DaviesMFHeis

/-- **Lemma F.8** (p. 55). The coefficients `d^ℓ_{s,s'}` of Lemma F.5 are real, the off-diagonal
ones (`s' ≠ s`) are non-positive, and they are monotonically increasing in `ℓ` for valid spins
(`d^ℓ_{s,s'} ≤ d^{ℓ+1}_{s,s'}` when `s, s' ≥ (ℓ+1)/2`). The phase of `T_{s,ℓ,q}` is `(−1)^{s−m₁}`
(see the definitions module). -/
theorem lemma_F_8 (β : ℝ) (hβ : 0 ≤ β) (n : ℕ) (hn : 1 ≤ n) :
    (∀ ℓ : ℕ, ∀ s ∈ spins n, ∀ s' ∈ spins n, (ℓ : ℝ) ≤ 2 * s → (ℓ : ℝ) ≤ 2 * s' →
      (dcoef β n ℓ s s').im = 0 ∧ (s' ≠ s → (dcoef β n ℓ s s').re ≤ 0)) ∧
    (∀ ℓ : ℕ, ∀ s ∈ spins n, ∀ s' ∈ spins n, ((ℓ + 1 : ℕ) : ℝ) ≤ 2 * s →
      ((ℓ + 1 : ℕ) : ℝ) ≤ 2 * s' → (dcoef β n ℓ s s').re ≤ (dcoef β n (ℓ + 1) s s').re) := by sorry

end DaviesMFHeis

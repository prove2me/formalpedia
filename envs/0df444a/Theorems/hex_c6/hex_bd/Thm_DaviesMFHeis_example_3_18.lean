-- Prove2me | Theorems.hex_c6.hex_bd.Thm_DaviesMFHeis_example_3_18
-- name    : DaviesMFHeis.example_3_18
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:16:54.841333+00:00
-- url     : https://prove2.me/theorems/c6bda5b0-e5f2-5ec0-ba14-ae43abc4b790
-- title:
--   Example 3.18 — $\mathcal A^{(\ell,\ell)}=\mathrm{span}\{T_{s,\ell,\ell}\}=\mathrm{span}\{(S^+_{\rm tot})^\ell\Pi_s\}$
-- statement:
--   **Example 3.18.** For $n\ge1$ and $1\le\ell\le n$,
--
--   $$\mathcal A^{(\ell,\ell)}=\mathrm{span}\{T_{s,\ell,\ell}:s\in\mathcal S,\ s\ge\ell/2\}=\mathrm{span}\{(S^+_{\rm tot})^\ell\,\Pi_s:\ s\in\mathcal S,\ s\ge\ell/2\},$$
--
--   with $S^+_{\rm tot}=S^X_{\rm tot}+iS^Y_{\rm tot}$: the highest-weight vectors of the spin-$\ell$ part of $\mathrm{comm}(S_n)$.
--
--   Differences from the source:
--   - reading: A^(ℓ,ℓ) = span{T_{s,ℓ,ℓ}} (by Definition 3.15, A^(ℓ,q) := span{T_{s,ℓ,q} : s ≥ ℓ/2}) → A^(ℓ,q) is the joint eigenspace (Casimir ℓ(ℓ+1), ad_{S^Z_tot} = q) in comm(S_n); its equality with span{T_{s,ℓ,ℓ}} is part of the statement; reason: Eq. (3.38) identifies the two descriptions; stating both keeps the claim of the example
--   - encoding: T_{s,ℓ,q} by its matrix elements in a standard basis |s,m,r⟩ (Definition F.2) → T_{s,ℓ,q} built from E^{(s)}_{m₁m₂} = (S⁻_tot)^{s−m₁} P_{s,s} (S⁺_tot)^{s−m₂}/(ν_{s−m₁}ν_{s−m₂}) = Σ_r |s,m₁,r⟩⟨s,m₂,r|, Condon–Shortley Clebsch–Gordan coefficients by Racah's formula; reason: this is the same operator for every standard basis satisfying (A.5), so no basis has to be chosen
--   - encoding: phase (−1)^{m₁} in (F.4) → phase (−1)^{s−m₁}; reason: the printed power is undefined for half-integer m₁ (odd n); the two differ by the factor (−1)^s, constant on each spin block, which changes neither the eigen-relations, the spans nor the orthonormality
-- source:
--   Basso, Bergamaschi, Lin, Ragone, Stubbs, Spectral Gap of the Davies Generator for the Mean-Field Heisenberg Model, arXiv:2607.21798v1, Example 3.18, p. 17

import Definitions.hex_84.hex_4b.Def_DaviesMFHeis_Tensors

open Matrix MFHeisGibbs Set

namespace DaviesMFHeis

/-- **Example 3.18** (p. 17). For `1 ≤ ℓ ≤ n`,
`A^(ℓ,ℓ) = span{T_{s,ℓ,ℓ}} = span{(S⁺_tot)^ℓ Π_s : s ∈ S, s ≥ ℓ/2}`. -/
theorem example_3_18 (n : ℕ) (hn : 1 ≤ n) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (hℓn : ℓ ≤ n) :
    Asec2 n ℓ ℓ = Submodule.span ℂ ((fun s => Tsph n s ℓ ℓ) ''
      {s | s ∈ spins n ∧ (ℓ : ℝ) ≤ 2 * s}) ∧
    Submodule.span ℂ ((fun s => Tsph n s ℓ ℓ) '' {s | s ∈ spins n ∧ (ℓ : ℝ) ≤ 2 * s}) =
      Submodule.span ℂ ((fun s => Splus n ^ ℓ * Pi n s) '' {s | s ∈ spins n ∧ (ℓ : ℝ) ≤ 2 * s}) := by sorry

end DaviesMFHeis

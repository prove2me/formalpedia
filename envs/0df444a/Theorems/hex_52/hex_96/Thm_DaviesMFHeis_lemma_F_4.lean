-- Prove2me | Theorems.hex_52.hex_96.Thm_DaviesMFHeis_lemma_F_4
-- name    : DaviesMFHeis.lemma_F_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:16:48.905856+00:00
-- url     : https://prove2.me/theorems/52964f47-c48d-5fe2-805b-c37140d98c66
-- title:
--   Lemma F.4 — the $T_{s,\ell,q}$ form a Hilbert–Schmidt orthonormal basis of $\mathrm{comm}(S_n)$
-- statement:
--   **Lemma F.4.** For $n\ge1$, the operators $T_{s,\ell,q}$ with admissible labels ($s\in\mathcal S$, $2s\ge\ell$, $|q|\le\ell$) are orthonormal for the Hilbert–Schmidt inner product,
--
--   $$\mathrm{Tr}\big[T_{s,\ell,q}^\dagger T_{s',\ell',q'}\big]=\delta_{ss'}\delta_{\ell\ell'}\delta_{qq'},$$
--
--   and they span $\mathrm{comm}(S_n)$.
--
--   Differences from the source:
--   - encoding: T_{s,ℓ,q} by its matrix elements in a standard basis |s,m,r⟩ (Definition F.2) → T_{s,ℓ,q} built from E^{(s)}_{m₁m₂} = (S⁻_tot)^{s−m₁} P_{s,s} (S⁺_tot)^{s−m₂}/(ν_{s−m₁}ν_{s−m₂}) = Σ_r |s,m₁,r⟩⟨s,m₂,r|, Condon–Shortley Clebsch–Gordan coefficients by Racah's formula; reason: this is the same operator for every standard basis satisfying (A.5), so no basis has to be chosen
--   - encoding: phase (−1)^{m₁} in (F.4) → phase (−1)^{s−m₁}; reason: the printed power is undefined for half-integer m₁ (odd n); the two differ by the factor (−1)^s, constant on each spin block, which changes neither the eigen-relations, the spans nor the orthonormality
-- source:
--   Basso, Bergamaschi, Lin, Ragone, Stubbs, Spectral Gap of the Davies Generator for the Mean-Field Heisenberg Model, arXiv:2607.21798v1, Lemma F.4, p. 54

import Definitions.hex_84.hex_4b.Def_DaviesMFHeis_Tensors

open Matrix MFHeisGibbs Set

namespace DaviesMFHeis

open Classical in
/-- **Lemma F.4** (p. 54). The `T_{s,ℓ,q}` (admissible labels) form a Hilbert–Schmidt orthonormal
basis of `comm(S_n)`. -/
theorem lemma_F_4 (n : ℕ) (hn : 1 ≤ n) :
    (∀ (s : ℝ) (ℓ : ℕ) (q : ℤ) (s' : ℝ) (ℓ' : ℕ) (q' : ℤ),
      ValidLabel n s ℓ q → ValidLabel n s' ℓ' q' →
        trace ((Tsph n s ℓ q)ᴴ * Tsph n s' ℓ' q') = if (s, ℓ, q) = (s', ℓ', q') then 1 else 0) ∧
    Submodule.span ℂ {X | ∃ (s : ℝ) (ℓ : ℕ) (q : ℤ), ValidLabel n s ℓ q ∧ X = Tsph n s ℓ q} =
      commSn n := by sorry

end DaviesMFHeis

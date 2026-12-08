-- Prove2me | Theorems.hex_55.hex_27.Thm_FaginSpectra_section_9_poly
-- name    : FaginSpectra.section_9_poly
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:29:36.091902+00:00
-- url     : https://prove2.me/theorems/55279d03-209c-5021-bcdf-97be25a106d4
-- title:
--   Unnumbered result, Section 9: polynomial preimages $\{n:p(n)\in S\}$ of spectra are spectra
-- statement:
--   For each spectrum $S$ and each polynomial $p$ with rational coefficients, the set of positive integers $n$ with $p(n)\in S$ is a spectrum.
--
--   Differences from the source:
--   - encoding: {n : p(n) ∈ S} → {n ∈ ℕ+ : p(n) = m in ℚ for some m ∈ S}; reason: n ranges over positive integers (a spectrum is a set of positive integers); p(n) ∈ S means that the rational p(n) is a member of S
--   - encoding: finite structures with a nonempty finite universe; spectrum {n : ⟨n⟩ ⊨ ∃Tσ} (pp. 47-49) → finite structures carried by types in Type (FinStr); S ∪ T for disjoint S, T is Mathlib's sum language; spectrumOf T σ evaluated on the universe Fin n; reason: satisfaction is invariant under isomorphism, so the classes are the same
-- source:
--   Fagin 1974, SIAM-AMS Proc. 7, Unnumbered result, Section 9 (PDF 28): polynomial preimages of spectra, p. 69 (PDF 28)

import Definitions.hex_85.hex_88.Def_FaginSpectra_Logic

set_option autoImplicit false

namespace FaginSpectra

/-- Unnumbered result, Section 9 (p. 69, PDF 28). For each spectrum `S` and each polynomial `p`
with rational coefficients, `{n : p(n) ∈ S}` is a spectrum. -/
theorem section_9_poly (S : Set ℕ+) (hS : IsSpectrum S) (p : Polynomial ℚ) :
    IsSpectrum {n : ℕ+ | ∃ m ∈ S, p.eval ((n : ℕ) : ℚ) = ((m : ℕ) : ℚ)} := by sorry

end FaginSpectra

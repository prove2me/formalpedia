-- Prove2me | Theorems.hex_5b.hex_38.Thm_FaginSpectra_theorem_31
-- name    : FaginSpectra.theorem_31
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:29:25.810734+00:00
-- url     : https://prove2.me/theorems/5b38a62e-5833-5ecb-ae31-b91baa72413d
-- title:
--   Theorem 31: a spectrum $S$ with $\{n:2^n\in S\}$ not a spectrum
-- statement:
--   There is a spectrum $S$ such that $\{n:2^n\in S\}$ is not a spectrum.
--
--   Differences from the source:
--   - encoding: finite structures with a nonempty finite universe; spectrum {n : ⟨n⟩ ⊨ ∃Tσ} (pp. 47-49) → finite structures carried by types in Type (FinStr); S ∪ T for disjoint S, T is Mathlib's sum language; spectrumOf T σ evaluated on the universe Fin n; reason: satisfaction is invariant under isomorphism, so the classes are the same
-- source:
--   Fagin 1974, SIAM-AMS Proc. 7, Theorem 31, p. 70 (PDF 29)

import Definitions.hex_85.hex_88.Def_FaginSpectra_Logic

set_option autoImplicit false

namespace FaginSpectra

/-- Theorem 31 (p. 70, PDF 29). There is a spectrum `S` such that `{n : 2ⁿ ∈ S}` is not a
spectrum. -/
theorem theorem_31 :
    ∃ S : Set ℕ+, IsSpectrum S ∧ ¬ IsSpectrum {n : ℕ+ | (2 : ℕ+) ^ (n : ℕ) ∈ S} := by sorry

end FaginSpectra

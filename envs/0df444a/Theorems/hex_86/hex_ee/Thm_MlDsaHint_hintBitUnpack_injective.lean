-- Prove2me | Theorems.hex_86.hex_ee.Thm_MlDsaHint_hintBitUnpack_injective
-- name    : MlDsaHint.hintBitUnpack_injective
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-18T03:08:31.413048+00:00
-- url     : https://prove2.me/theorems/86ee7fea-cbc0-57c6-bf33-170962ac7d96
-- title:
--   A hint has exactly one accepted encoding (no hint malleability)
-- statement:
--   **A hint has one accepted encoding.** Let $\omega<256$ and let $y_1,y_2$ be byte strings of length $\omega+k$ that HintBitUnpack accepts and that decode to the same hint $\mathbf h$. Then $y_1=y_2$. Consequently two different byte strings in the hint position of a signature cannot represent the same hint, so the hint encoding adds no signature malleability. Limits: the hint field only; the encodings of $\tilde c$ and $\mathbf z$ are not covered, and nothing is claimed about strong unforgeability.
-- source:
--   NIST FIPS 204 (Aug 13 2024), https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.204.pdf, Section 7.1, Algorithms 20 and 21; Section 7.2 (sigEncode, Algorithms 26 and 27)

import Mathlib
import Definitions.hex_ab.hex_57.Def_MlDsaHint

namespace MlDsaHint

/-- No hint malleability (FIPS 204 Algorithm 21): two accepted byte strings of length `ω + k` that decode to
the same hint are equal, so a hint has exactly one accepted encoding. -/
theorem hintBitUnpack_injective (ω k : ℕ) (hω : ω < 256) (y₁ y₂ : List (Fin 256))
    (h₁ : y₁.length = ω + k) (h₂ : y₂.length = ω + k) (h : List (Finset (Fin 256)))
    (hu₁ : hintBitUnpack ω k y₁ = some h) (hu₂ : hintBitUnpack ω k y₂ = some h) : y₁ = y₂ := by sorry

end MlDsaHint

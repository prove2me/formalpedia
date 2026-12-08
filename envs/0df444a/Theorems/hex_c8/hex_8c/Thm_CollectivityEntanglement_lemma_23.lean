-- Prove2me | Theorems.hex_c8.hex_8c.Thm_CollectivityEntanglement_lemma_23
-- name    : CollectivityEntanglement.lemma_23
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:42:15.234019+00:00
-- url     : https://prove2.me/theorems/c88c9b54-2b2a-5856-bb0c-08e4a690a8b6
-- title:
--   Lemma 23 — gap transfer ∆_F ≥ (1−f²)^{1/2} − 4R/(1−R)
-- statement:
--   Assume f ≤ 1/2 and R < 1. Then ∆_F ≥ √(1 − f^2) − 4R/(1 − R). In particular, positivity of the right-hand side proves uniqueness of the spin ground state.
--
--   Differences from the source:
--   - encoding: "positivity of the right-hand side proves uniqueness" → second conjunct: if the right-hand side is positive then E₀(H_F) < E₁(H_F) (eigenvalues with multiplicity); reason: same content
-- source:
--   D. Kim, T. Kuwahara, Collectivity limits quantum entanglement, arXiv:2609.36113v2, Supplementary Lemma 23, p. 87 (PDF 102)

import Mathlib
import Definitions.hex_7a.hex_95.Def_CollectivityEntanglement_SpinModels

set_option autoImplicit false

open scoped BigOperators Matrix

namespace CollectivityEntanglement

open Classical

/-- Lemma 23 (Supplementary p. 87, PDF 102). Assume `f ≤ 1/2` and `R < 1`. Then
`∆_F ≥ (1 − f²)^{1/2} − 4R/(1 − R)`; in particular, positivity of the right-hand side proves
uniqueness of the spin ground state (`∆_F` counts eigenvalues with multiplicity). -/
theorem lemma_23 (D ℓ : ℕ) (α : ℝ) (hD : 1 ≤ D) (hα0 : 0 ≤ α) (hαD : α < D) (hℓ : 2 ≤ ℓ)
    (hev : Even ℓ) (hf : fF D ℓ α ≤ 1 / 2) (hR : RF D ℓ α < 1) :
    Real.sqrt (1 - fF D ℓ α ^ 2) - 4 * RF D ℓ α / (1 - RF D ℓ α) ≤ gapF D ℓ α ∧
      (0 < Real.sqrt (1 - fF D ℓ α ^ 2) - 4 * RF D ℓ α / (1 - RF D ℓ α) →
        E0 (HF D ℓ α) < E1 (HF D ℓ α)) := by sorry

end CollectivityEntanglement

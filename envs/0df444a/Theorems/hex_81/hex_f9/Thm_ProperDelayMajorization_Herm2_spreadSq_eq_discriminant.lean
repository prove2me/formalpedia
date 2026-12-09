-- Prove2me | Theorems.hex_81.hex_f9.Thm_ProperDelayMajorization_Herm2_spreadSq_eq_discriminant
-- name    : ProperDelayMajorization.Herm2.spreadSq_eq_discriminant
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T15:12:30.709546+00:00
-- url     : https://prove2.me/theorems/81f9511c-0d9e-509a-84c2-ccdc88ef4795
-- title:
--   Spread Sq eq discriminant: Exact algebraic identity `(λ₁ - λ₂)² = tr(Q)² - 4 det(Q) = (a - c)² + 4 |b|²`
-- statement:
--   Exact algebraic identity `(λ₁ - λ₂)² = tr(Q)² - 4 det(Q) = (a - c)² + 4 |b|²`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ProperDelayMajorization.Herm2.spreadSq_eq_discriminant` from `lean/ProperDelayMajorization.lean` (`ARR-2026-127X6SRKAV9ZSVFM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Proper-Delay Spectra Majorize Subspace Rotation: Exact Finsler Resource Laws for Passive Networks", AIRR.SCIENCE record ARR-2026-127X6SRKAV9ZSVFM, https://airr.science/papers/ARR-2026-127X6SRKAV9ZSVFM/ â€” lean/ProperDelayMajorization.lean#L266-L278

import Definitions.hex_4d.hex_2c.Def_ProperDelayMajorization_9ZSVFM

open ProperDelayMajorization ProperDelayMajorization.GInt ProperDelayMajorization.Herm2 GInt Herm2

theorem ProperDelayMajorization.Herm2.spreadSq_eq_discriminant (Q : Herm2) :
    Q.spreadSq = Q.trace * Q.trace - 4 * Q.det := by sorry

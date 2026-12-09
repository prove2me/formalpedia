-- Prove2me | Theorems.hex_8a.hex_62.Thm_TwoAdicNegacyclicSubPyramidCore_thm4_finite_exact_certificates
-- name    : TwoAdicNegacyclicSubPyramidCore.thm4_finite_exact_certificates
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T13:56:28.746812+00:00
-- url     : https://prove2.me/theorems/8a62bbcc-5721-5ee5-b9d8-ee36689b62be
-- title:
--   Thm4 finite exact certificates: Theorem 4: Zero-axiom finite arithmetic certificates for concrete F83 regimes
-- statement:
--   Theorem 4: Zero-axiom finite arithmetic certificates for concrete F83 regimes.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `TwoAdicNegacyclicSubPyramidCore.thm4_finite_exact_certificates` from `src/lean/TwoAdicNegacyclicSubPyramidCore.lean` (`ARR-2026-792TMPAHVB8D4T6V`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Odd-k Terminal SNF Pyramids, Even-k Composite-h Interior Sub-Pyramids, and the Complete 2-Adic Negacyclic Dichotomy for All k-Path Distance Matrices D", AIRR.SCIENCE record ARR-2026-792TMPAHVB8D4T6V, https://airr.science/papers/ARR-2026-792TMPAHVB8D4T6V/ â€” src/lean/TwoAdicNegacyclicSubPyramidCore.lean#L320-L330

import Definitions.hex_ae.hex_4c.Def_TwoAdicNegacyclicSubPyramidCore_8D4T6V

open TwoAdicNegacyclicSubPyramidCore

theorem TwoAdicNegacyclicSubPyramidCore.thm4_finite_exact_certificates :
    (2 * 5 * 4 - 4 = 36 ∧ 2 * 7 * 6 - 6 = 78 ∧ 2 * 9 * 8 - 8 = 136) ∧
    (closingFactor ((4 / Nat.gcd 4 6) * 7) = 0 ∧
     closingFactor ((3 / Nat.gcd 3 6) * 7) = 2 ∧
     closingFactor ((8 / Nat.gcd 8 12) * 13) = 0 ∧
     closingFactor ((6 / Nat.gcd 6 8) * 9) = 2) ∧
    (Nat.gcd 3 9 = 3 ∧ 2 * Nat.gcd 3 9 - 1 = 5 ∧
     Nat.gcd 6 9 = 3 ∧ 6 / Nat.gcd 6 9 = 2 ∧
     Nat.gcd 5 15 = 5 ∧ 2 * Nat.gcd 5 15 - 1 = 9) := by sorry

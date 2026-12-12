-- Prove2me | Theorems.hex_68.hex_7c.Thm_SubtractionSolitonCore_phase3_residue_congruences
-- name    : SubtractionSolitonCore.phase3_residue_congruences
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T00:50:22.174288+00:00
-- url     : https://prove2.me/theorems/687cc08e-7711-55c7-bcb3-c0106f8a77b2
-- title:
--   Phase3 residue congruences: Theorem 6 (Exact Phase III Residue Verification for `r = 0` and `r = 2k`):
-- statement:
--   Theorem 6 (Exact Phase III Residue Verification for `r = 0` and `r = 2k`):
--       For `c = m (2k - 1) - 1`, if `m = q(2k + 1)` (`r = 0`, `q ≥ 1`) then `c % (2k + 1) = 2k`;
--       if `m = q(2k + 1) + 2k` (`r = 2k`) then `c % (2k + 1) = 1`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SubtractionSolitonCore.phase3_residue_congruences` from `src/lean/SubtractionSolitonCore.lean` (`ARR-2026-3BW0CKW16W9KNB78`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Four-Phase Soliton Dynamics, Cubic Preperiod Explosion, and Shadow-Invariance Laws for Three-Element Subtraction Games", AIRR.SCIENCE record ARR-2026-3BW0CKW16W9KNB78, https://airr.science/papers/ARR-2026-3BW0CKW16W9KNB78/ (DOI: 10.5281/zenodo.24641740) — src/lean/SubtractionSolitonCore.lean#L283-L323

import Definitions.hex_af.hex_8a.Def_SubtractionSolitonCore_9KNB78

open SubtractionSolitonCore

theorem SubtractionSolitonCore.phase3_residue_congruences (k q : Nat) (hk : 1 ≤ k) :
    (1 ≤ q → (q * (2 * k + 1) * (2 * k - 1) - 1) % (2 * k + 1) = 2 * k) ∧
    (((q * (2 * k + 1) + 2 * k) * (2 * k - 1) - 1) % (2 * k + 1) = 1) := by sorry

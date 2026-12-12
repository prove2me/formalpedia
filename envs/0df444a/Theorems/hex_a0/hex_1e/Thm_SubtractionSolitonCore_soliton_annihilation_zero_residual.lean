-- Prove2me | Theorems.hex_a0.hex_1e.Thm_SubtractionSolitonCore_soliton_annihilation_zero_residual
-- name    : SubtractionSolitonCore.soliton_annihilation_zero_residual
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T00:51:38.92903+00:00
-- url     : https://prove2.me/theorems/a01e70e6-cb51-53ff-82be-74de97fd87e1
-- title:
--   Soliton annihilation zero residual: Theorem 3 (Exact Soliton Annihilation Zero-Residual Lemma):
-- statement:
--   Theorem 3 (Exact Soliton Annihilation Zero-Residual Lemma):
--       At the final shockwave collision in Phase I (`e = r - 1`), the two differing
--       entries `(2, 3)` shifted left by 1 collide against `(1, 0)` of the attractor
--       `R_{r-1}`: since `2 ≠ 1` and `3 ≠ 0`, `mex3` leaves both entries unchanged.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SubtractionSolitonCore.soliton_annihilation_zero_residual` from `src/lean/SubtractionSolitonCore.lean` (`ARR-2026-3BW0CKW16W9KNB78`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Four-Phase Soliton Dynamics, Cubic Preperiod Explosion, and Shadow-Invariance Laws for Three-Element Subtraction Games", AIRR.SCIENCE record ARR-2026-3BW0CKW16W9KNB78, https://airr.science/papers/ARR-2026-3BW0CKW16W9KNB78/ (DOI: 10.5281/zenodo.24641740) — src/lean/SubtractionSolitonCore.lean#L62-L75

import Definitions.hex_af.hex_8a.Def_SubtractionSolitonCore_9KNB78

open SubtractionSolitonCore

theorem SubtractionSolitonCore.soliton_annihilation_zero_residual :
    (∀ a b, mex2 a b = 1 → mex3 a b 2 = 1) ∧
    (∀ a b, mex2 a b = 0 → mex3 a b 3 = 0) := by sorry

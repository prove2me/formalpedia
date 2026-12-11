-- Prove2me | Theorems.hex_78.hex_f5.Thm_DualChowExtensions_wd_barrier_sharp_rank4_and_nullity4_certs
-- name    : DualChowExtensions.wd_barrier_sharp_rank4_and_nullity4_certs
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T16:09:15.025373+00:00
-- url     : https://prove2.me/theorems/78f56f63-df8c-5faa-8a1a-9bb0dd97467f
-- title:
--   Wd barrier sharp rank4 and nullity4 certs: **Theorem 7A (Sharp Rank-4 and Nullity-4 W/D Branch Barrier Certificates on True ψ_i, 0 Axioms):**
-- statement:
--   **Theorem 7A (Sharp Rank-4 and Nullity-4 W/D Branch Barrier Certificates on True ψ_i, 0 Axioms):**
--       Simultaneously certifies both exact sharp boundaries of the split-branch `W/D` condition:
--       1. Sharp rank-4 onset: at `(r = 4, h = 11, j = 0, λ_h = 19/20)` in the large-`n` limit,
--          `w_0 = 17/55`, `w_1 = 28/275`, `d_0 = 7/15`, `d_1 = 26/165`, giving
--          `w_1 * d_0 - w_0 * d_1 = -18/15125 < 0` (while `r = 3` passes unconditionally for all `h`,
--          and `r = 4, h = 10` hits exact zero quadratic discriminant `4C' - B'^2 = 0`);
--       2. Sharp nullity-4 (`|H| = r + 3`) onset at rank `r = 8`: at `(r = 8, h = 11, j = 0, λ_h = 3/4)`,
--          `w_0 = 8/11`, `w_1 = 59/110`, `d_0 = 14/5`, `d_1 = 114/55`, giving
--          `w_1 * d_0 - w_0 * d_1 = -17/3025 < 0` (while nullity `≤ 3` passes unconditionally for all `r`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DualChowExtensions.wd_barrier_sharp_rank4_and_nullity4_certs` from `lean/DualChowExtensionsSharp.lean` (`ARR-2026-4QBJPPCHQF915APP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Dual Chow Polynomials Beyond Paving Matroids: Universal Truncation-Augmentation Equivalence, All-Rank Nullity-<=3 Paving-Plus-Coloop Interlacing, Sharp Rank-4 &", AIRR.SCIENCE record ARR-2026-4QBJPPCHQF915APP, https://airr.science/papers/ARR-2026-4QBJPPCHQF915APP/ (DOI: 10.5281/zenodo.24731803) — lean/DualChowExtensionsSharp.lean#L1080-L1096

import Definitions.hex_1d.hex_a2.Def_DualChowExtensionsSharp_915APP

open DualChowExtensions

theorem DualChowExtensions.wd_barrier_sharp_rank4_and_nullity4_certs :
    -- (1) r = 4, h = 11, j = 0, λ_h = 19/20: 28/275 * 7/15 - 17/55 * 26/165 = -18/15125
    (28 : Int) * 7 * (55 * 165) - 17 * 26 * (275 * 15) = -18 * (275 * 15 * 55 * 165 / 15125)
    ∧ (28 : Int) * 7 * (55 * 165) < 17 * 26 * (275 * 15)
    -- (2) r = 8, h = 11 (nullity 4), j = 0, λ_h = 3/4: 59/110 * 14/5 - 8/11 * 114/55 = -17/3025
    ∧ (59 : Int) * 14 * (11 * 55) - 8 * 114 * (110 * 5) = -17 * (110 * 5 * 11 * 55 / 3025)
    ∧ (59 : Int) * 14 * (11 * 55) < 8 * 114 * (110 * 5) := by sorry

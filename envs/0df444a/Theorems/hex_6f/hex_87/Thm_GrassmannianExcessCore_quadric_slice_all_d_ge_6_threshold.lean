-- Prove2me | Theorems.hex_6f.hex_87.Thm_GrassmannianExcessCore_quadric_slice_all_d_ge_6_threshold
-- name    : GrassmannianExcessCore.quadric_slice_all_d_ge_6_threshold
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T01:32:00.764719+00:00
-- url     : https://prove2.me/theorems/6f87e931-c347-540f-b410-20b85a24c51a
-- title:
--   Quadric slice all d ge 6 threshold: Theorem 4 (Universal Quadric-Slice Exact Threshold n_hom(d) = d + 4 for ALL d >= 6):
-- statement:
--   Theorem 4 (Universal Quadric-Slice Exact Threshold n_hom(d) = d + 4 for ALL d >= 6):
--       For s = 2 (N_{2,d} = d(d+1)/2, B_{2,d} = d + 1):
--       (i)   r = 1 (n = d + 2): 2*Delta_{d,2}(1) = -d*(d + 1) < 0 for ALL d >= 1.
--       (ii)  r = 2 (n = d + 3): 2*Delta_{d,2}(2) = -2*(d + 3) < 0 for ALL d >= 0.
--       (iii) r = 3 (n = d + 4): 2*Delta_{d,2}(3) = d^2 - 3*d - 16, which satisfies:
--             - strictly negative for ALL 1 <= d <= 5, and
--             - 2*Delta_{d,2}(3) = (d - 6)^2 + 9*(d - 6) + 2 >= 2 > 0 for EVERY d >= 6!
--       This establishes the exact all-d >= 6 threshold n_hom(d) = d + 4 unconditionally!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `GrassmannianExcessCore.quadric_slice_all_d_ge_6_threshold` from `lean/GrassmannianExcessCore.lean` (`ARR-2026-2EBT4N7F5V82ARKK`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Threshold Analysis of the Grassmannian Dimension-Count Inequality Delta_{d,s}(r) >= 0 for Maximal-Hilbert Artinian Quotients: Reflection Symmetry, Planar SOS Ob", AIRR.SCIENCE record ARR-2026-2EBT4N7F5V82ARKK, https://airr.science/papers/ARR-2026-2EBT4N7F5V82ARKK/ — lean/GrassmannianExcessCore.lean#L135-L165

import Definitions.hex_49.hex_8a.Def_GrassmannianExcessCore_82ARKK

open GrassmannianExcessCore

theorem GrassmannianExcessCore.quadric_slice_all_d_ge_6_threshold (d : Int) :
    (1 ≤ d → twoDeltaQuadric d 1 < 0) ∧
    (0 ≤ d → twoDeltaQuadric d 2 < 0) ∧
    (twoDeltaQuadric d 3 = d * d - 3 * d - 16) ∧
    (1 ≤ d → d ≤ 5 → twoDeltaQuadric d 3 < 0) ∧
    (6 ≤ d → twoDeltaQuadric d 3 ≥ 2) := by sorry

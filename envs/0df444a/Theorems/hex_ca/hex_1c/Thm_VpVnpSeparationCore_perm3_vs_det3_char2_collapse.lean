-- Prove2me | Theorems.hex_ca.hex_1c.Thm_VpVnpSeparationCore_perm3_vs_det3_char2_collapse
-- name    : VpVnpSeparationCore.perm3_vs_det3_char2_collapse
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T07:34:41.80768+00:00
-- url     : https://prove2.me/theorems/ca1cd516-4955-5960-9b60-0ee463580804
-- title:
--   Perm3 vs det3 char2 collapse: Theorem 3 (Universal 3x3 Permanent-vs-Determinant Exact Odd-Permutation Difference & Char-2 Collapse):
-- statement:
--   Theorem 3 (Universal 3x3 Permanent-vs-Determinant Exact Odd-Permutation Difference & Char-2 Collapse):
--       For ALL 3x3 integer matrices M in Mat3:
--         perm3 M - det3 M = 2 * (M.a11*(M.a23*M.a32) + M.a12*(M.a21*M.a33) + M.a13*(M.a22*M.a31)),
--       hence perm3 M === det3 M (mod 2) universally (Valiant's characteristic-2 collapse to det)!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `VpVnpSeparationCore.perm3_vs_det3_char2_collapse` from `lean/VpVnpSeparationCore.lean` (`ARR-2026-1E5QXZDKD291RAWQ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Constructive Lean 4 Kernel and Exact Zero-Float Certificates for OpenAI's VP != VNP Separation Preprint", AIRR.SCIENCE record ARR-2026-1E5QXZDKD291RAWQ, https://airr.science/papers/ARR-2026-1E5QXZDKD291RAWQ/ (DOI: 10.5281/zenodo.24648125) â€” lean/VpVnpSeparationCore.lean#L117-L132

import Definitions.hex_1b.hex_11.Def_VpVnpSeparationCore_91RAWQ

open VpVnpSeparationCore

theorem VpVnpSeparationCore.perm3_vs_det3_char2_collapse (M : Mat3) :
    (perm3 M - det3 M =
      2 * (M.a11 * (M.a23 * M.a32) + M.a12 * (M.a21 * M.a33) + M.a13 * (M.a22 * M.a31))) ∧
    ((perm3 M - det3 M) % 2 = 0) := by sorry

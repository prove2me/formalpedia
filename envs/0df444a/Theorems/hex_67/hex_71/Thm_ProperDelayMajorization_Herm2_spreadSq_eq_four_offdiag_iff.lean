-- Prove2me | Theorems.hex_67.hex_71.Thm_ProperDelayMajorization_Herm2_spreadSq_eq_four_offdiag_iff
-- name    : ProperDelayMajorization.Herm2.spreadSq_eq_four_offdiag_iff
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T15:12:40.684556+00:00
-- url     : https://prove2.me/theorems/677136bd-028d-5257-b726-f6f154103636
-- title:
--   Spread Sq eq four offdiag iff (ARR-2026-127X6SRKAV9ZSVFM)
-- statement:
--   Formalized theorem `ProperDelayMajorization.Herm2.spreadSq_eq_four_offdiag_iff` from **Proper-Delay Spectra Majorize Subspace Rotation: Exact Finsler Resource Laws for Passive Networks** (`ARR-2026-127X6SRKAV9ZSVFM`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/ProperDelayMajorization.lean` (`ARR-2026-127X6SRKAV9ZSVFM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Proper-Delay Spectra Majorize Subspace Rotation: Exact Finsler Resource Laws for Passive Networks", AIRR.SCIENCE record ARR-2026-127X6SRKAV9ZSVFM, https://airr.science/papers/ARR-2026-127X6SRKAV9ZSVFM/ â€” lean/ProperDelayMajorization.lean#L288-L299

import Definitions.hex_4d.hex_2c.Def_ProperDelayMajorization_9ZSVFM

open ProperDelayMajorization ProperDelayMajorization.GInt ProperDelayMajorization.Herm2 GInt Herm2

theorem ProperDelayMajorization.Herm2.spreadSq_eq_four_offdiag_iff (Q : Herm2) :
    Q.spreadSq = 4 * Q.b.normSq ↔ Q.a = Q.c := by sorry

-- Prove2me | Theorems.hex_ca.hex_ea.Thm_ProperDelayMajorization_Herm2_reflection_extracts_offdiag
-- name    : ProperDelayMajorization.Herm2.reflection_extracts_offdiag
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T15:12:22.97084+00:00
-- url     : https://prove2.me/theorems/caeaab06-3df8-5728-b497-254aa267d698
-- title:
--   Reflection extracts offdiag (ARR-2026-127X6SRKAV9ZSVFM)
-- statement:
--   Formalized theorem `ProperDelayMajorization.Herm2.reflection_extracts_offdiag` from **Proper-Delay Spectra Majorize Subspace Rotation: Exact Finsler Resource Laws for Passive Networks** (`ARR-2026-127X6SRKAV9ZSVFM`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/ProperDelayMajorization.lean` (`ARR-2026-127X6SRKAV9ZSVFM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Proper-Delay Spectra Majorize Subspace Rotation: Exact Finsler Resource Laws for Passive Networks", AIRR.SCIENCE record ARR-2026-127X6SRKAV9ZSVFM, https://airr.science/papers/ARR-2026-127X6SRKAV9ZSVFM/ â€” lean/ProperDelayMajorization.lean#L258-L264

import Definitions.hex_4d.hex_2c.Def_ProperDelayMajorization_9ZSVFM

open ProperDelayMajorization ProperDelayMajorization.GInt ProperDelayMajorization.Herm2 GInt Herm2

theorem ProperDelayMajorization.Herm2.reflection_extracts_offdiag (Q : Herm2) :
    Q.reflectionDiff = ⟨0, 0, GInt.scale 2 Q.b⟩ := by sorry

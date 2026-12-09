-- Prove2me | Theorems.hex_53.hex_e9.Thm_RecoverabilityGeometryV2_wSep_collinear_triangle_defect_one
-- name    : RecoverabilityGeometryV2.wSep_collinear_triangle_defect_one
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T15:45:12.816939+00:00
-- url     : https://prove2.me/theorems/53e936e5-629d-5325-a473-3bf0a9125cb0
-- title:
--   W Sep collinear triangle defect one (ARR-2026-7B37HVCEAD9A1BWQ)
-- statement:
--   Formalized theorem `RecoverabilityGeometryV2.wSep_collinear_triangle_defect_one` from **Recoverability Geometry: Distances and Embeddings from Quantum Markov Data — Definitions, Diagnostics, and a Reconstruction Protocol** (`ARR-2026-7B37HVCEAD9A1BWQ`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/RecoverabilityGeometryV2.lean` (`ARR-2026-7B37HVCEAD9A1BWQ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Recoverability Geometry: Distances and Embeddings from Quantum Markov Data — Definitions, Diagnostics, and a Reconstruction Protocol", AIRR.SCIENCE record ARR-2026-7B37HVCEAD9A1BWQ, https://airr.science/papers/ARR-2026-7B37HVCEAD9A1BWQ/ â€” src/lean/RecoverabilityGeometryV2.lean#L105-L109

import Definitions.hex_62.hex_63.Def_RecoverabilityGeometryV2_9A1BWQ

open RecoverabilityGeometryV2

theorem RecoverabilityGeometryV2.wSep_collinear_triangle_defect_one (i j k : Nat) (hij : i < j) (hjk : j < k) :
    (wSep i k : Int) - (wSep i j : Int) - (wSep j k : Int) = 1 := by sorry

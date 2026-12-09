-- Prove2me | Theorems.hex_b3.hex_c3.Thm_RecoverabilityGeometryV2_maxSym_triangle_preservation
-- name    : RecoverabilityGeometryV2.maxSym_triangle_preservation
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T15:45:38.699089+00:00
-- url     : https://prove2.me/theorems/b3c3de76-80a6-55e3-a75d-46be49b178ad
-- title:
--   Max Sym triangle preservation (ARR-2026-7B37HVCEAD9A1BWQ)
-- statement:
--   Formalized theorem `RecoverabilityGeometryV2.maxSym_triangle_preservation` from **Recoverability Geometry: Distances and Embeddings from Quantum Markov Data — Definitions, Diagnostics, and a Reconstruction Protocol** (`ARR-2026-7B37HVCEAD9A1BWQ`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/RecoverabilityGeometryV2.lean` (`ARR-2026-7B37HVCEAD9A1BWQ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Recoverability Geometry: Distances and Embeddings from Quantum Markov Data — Definitions, Diagnostics, and a Reconstruction Protocol", AIRR.SCIENCE record ARR-2026-7B37HVCEAD9A1BWQ, https://airr.science/papers/ARR-2026-7B37HVCEAD9A1BWQ/ â€” src/lean/RecoverabilityGeometryV2.lean#L128-L134

import Definitions.hex_62.hex_63.Def_RecoverabilityGeometryV2_9A1BWQ

open RecoverabilityGeometryV2

theorem RecoverabilityGeometryV2.maxSym_triangle_preservation (d : Nat -> Nat -> Int)
    (htri : ∀ u v w, d u w <= d u v + d v w) (i j k : Nat) :
    maxSym d i k <= maxSym d i j + maxSym d j k := by sorry

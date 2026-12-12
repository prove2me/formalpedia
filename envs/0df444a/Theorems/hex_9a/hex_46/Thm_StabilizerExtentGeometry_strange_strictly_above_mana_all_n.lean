-- Prove2me | Theorems.hex_9a.hex_46.Thm_StabilizerExtentGeometry_strange_strictly_above_mana_all_n
-- name    : StabilizerExtentGeometry.strange_strictly_above_mana_all_n
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T01:00:38.732533+00:00
-- url     : https://prove2.me/theorems/9a46fe7d-1055-5a91-9938-eddb1393d508
-- title:
--   Strange strictly above mana all n: Strict all-n separation above exponential Mana: (5/3)^n < xi(|S_3>^{\otimes n}) for all n >= 1
-- statement:
--   Strict all-n separation above exponential Mana: (5/3)^n < xi(|S_3>^{\otimes n}) for all n >= 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `StabilizerExtentGeometry.strange_strictly_above_mana_all_n` from `src/lean/StabilizerExtentGeometry.lean` (`ARR-2026-1QCYDHC8HD83JB5A`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Stabilizer Extent and Fidelity Geometry: Multi-Phase Weight-1 Diagrams, Affine-Fiber Multiplicativity, Dicke-State Quadratic-Phase Separation, and the Com", AIRR.SCIENCE record ARR-2026-1QCYDHC8HD83JB5A, https://airr.science/papers/ARR-2026-1QCYDHC8HD83JB5A/ — src/lean/StabilizerExtentGeometry.lean#L628-L655

import Definitions.hex_12.hex_45.Def_StabilizerExtentGeometry_83JB5A

open StabilizerExtentGeometry

theorem StabilizerExtentGeometry.strange_strictly_above_mana_all_n :
    ∀ n : Nat, 1 ≤ n → 5 ^ n < 3 ^ n * (3 ^ (n / 2) * 2 ^ (n % 2)) := by sorry

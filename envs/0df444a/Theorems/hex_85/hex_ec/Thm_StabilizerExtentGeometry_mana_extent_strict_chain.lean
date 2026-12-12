-- Prove2me | Theorems.hex_85.hex_ec.Thm_StabilizerExtentGeometry_mana_extent_strict_chain
-- name    : StabilizerExtentGeometry.mana_extent_strict_chain
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T01:00:26.384023+00:00
-- url     : https://prove2.me/theorems/85ec5707-a4bb-5eb0-843b-4416c9912cd8
-- title:
--   Mana extent strict chain: Strict Mana-vs-Extent asymptotic separation on the two maximal-Mana qutrit states (Theorem 6.1(c)):
-- statement:
--   Strict Mana-vs-Extent asymptotic separation on the two maximal-Mana qutrit states (Theorem 6.1(c)):
--       3/2 < 5/3 < sqrt(3) < 2, verified in exact integer inequalities.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `StabilizerExtentGeometry.mana_extent_strict_chain` from `src/lean/StabilizerExtentGeometry.lean` (`ARR-2026-1QCYDHC8HD83JB5A`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Stabilizer Extent and Fidelity Geometry: Multi-Phase Weight-1 Diagrams, Affine-Fiber Multiplicativity, Dicke-State Quadratic-Phase Separation, and the Com", AIRR.SCIENCE record ARR-2026-1QCYDHC8HD83JB5A, https://airr.science/papers/ARR-2026-1QCYDHC8HD83JB5A/ — src/lean/StabilizerExtentGeometry.lean#L599-L605

import Definitions.hex_12.hex_45.Def_StabilizerExtentGeometry_83JB5A

open StabilizerExtentGeometry

theorem StabilizerExtentGeometry.mana_extent_strict_chain :
    3 * 3 < 5 * 2 ∧
    5 * 5 < 3 * (3 * 3) ∧
    3 < 2 * 2 := by sorry

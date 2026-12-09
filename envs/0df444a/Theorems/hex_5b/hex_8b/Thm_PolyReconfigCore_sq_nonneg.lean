-- Prove2me | Theorems.hex_5b.hex_8b.Thm_PolyReconfigCore_sq_nonneg
-- name    : PolyReconfigCore.sq_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T23:18:40.016407+00:00
-- url     : https://prove2.me/theorems/5b8b02dd-14a1-59ae-a191-afd6b18c8d6b
-- title:
--   Sq nonneg (ARR-2026-2FNF76TQBF8W0SRK)
-- statement:
--   Formalized theorem `PolyReconfigCore.sq_nonneg` from **Machine-Checked Exact-Rational Polynomial Decomposition, Discrete Tomography Switch, and Legendre Cross-Polytope Coupling Certificates** (`ARR-2026-2FNF76TQBF8W0SRK`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/PolyReconfigCore.lean` (`ARR-2026-2FNF76TQBF8W0SRK`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked Exact-Rational Polynomial Decomposition, Discrete Tomography Switch, and Legendre Cross-Polytope Coupling Certificates", AIRR.SCIENCE record ARR-2026-2FNF76TQBF8W0SRK, https://airr.science/papers/ARR-2026-2FNF76TQBF8W0SRK/ (DOI: 10.5281/zenodo.24645616) â€” lean/PolyReconfigCore.lean#L16-L22

import Definitions.hex_cc.hex_32.Def_PolyReconfigCore_8W0SRK

open PolyReconfigCore

theorem PolyReconfigCore.sq_nonneg (z : Int) : 0 ≤ z * z := by sorry

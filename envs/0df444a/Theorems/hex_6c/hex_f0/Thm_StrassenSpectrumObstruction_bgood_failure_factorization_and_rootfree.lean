-- Prove2me | Theorems.hex_6c.hex_f0.Thm_StrassenSpectrumObstruction_bgood_failure_factorization_and_rootfree
-- name    : StrassenSpectrumObstruction.bgood_failure_factorization_and_rootfree
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T19:39:48.005132+00:00
-- url     : https://prove2.me/theorems/6cf08508-5dba-51a0-87e4-9e50ecf8c622
-- title:
--   Bgood failure factorization and rootfree: Theorem 4.2a (Exact algebraic identity behind all-t ∈ (0, 1) B-goodness failure)
-- statement:
--   Theorem 4.2a (Exact algebraic identity behind all-t ∈ (0, 1) B-goodness failure).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `StrassenSpectrumObstruction.bgood_failure_factorization_and_rootfree` from `lean/StrassenSpectrumObstruction.lean` (`ARR-2026-3777A0KH3T81X8ZP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Superadditivity Obstructions, Unbounded Non-Crossing Bipartition Failure, and Decomposable-Semiring Mechanization of Strassen Asymptotic Spectrum Interpolation", AIRR.SCIENCE record ARR-2026-3777A0KH3T81X8ZP, https://airr.science/papers/ARR-2026-3777A0KH3T81X8ZP/ (DOI: 10.5281/zenodo.24653429) — lean/StrassenSpectrumObstruction.lean#L518-L534

import Definitions.hex_be.hex_b4.Def_StrassenSpectrumObstruction_81X8ZP

open StrassenSpectrumObstruction

theorem StrassenSpectrumObstruction.bgood_failure_factorization_and_rootfree (r p q : Nat)
    (hr : 1 ≤ r) (hp : 0 < p) (hpq : p < q) :
    (∀ x y : Int, (x * y + 1) - (x + y) = (x - 1) * (y - 1)) ∧
    1 < (2 * r) ^ p ∧ 1 < (2 * r) ^ (q - p) := by sorry

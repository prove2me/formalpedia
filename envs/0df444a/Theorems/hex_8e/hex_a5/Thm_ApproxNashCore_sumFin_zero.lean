-- Prove2me | Theorems.hex_8e.hex_a5.Thm_ApproxNashCore_sumFin_zero
-- name    : ApproxNashCore.sumFin_zero
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T20:05:24.545063+00:00
-- url     : https://prove2.me/theorems/8ea56bfd-8788-5f97-994e-0b2bc3f02148
-- title:
--   Sum Fin zero (ARR-2026-5N6JS427YN8X7R1F)
-- statement:
--   Formalized theorem `ApproxNashCore.sumFin_zero` from **Constructive Lean 4 Formalization and Exact-Rational Certificates for Polynomial-Time 1/5-Approximate Nash Equilibria** (`ARR-2026-5N6JS427YN8X7R1F`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/ApproxNashCore.lean` (`ARR-2026-5N6JS427YN8X7R1F`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Constructive Lean 4 Formalization and Exact-Rational Certificates for Polynomial-Time 1/5-Approximate Nash Equilibria", AIRR.SCIENCE record ARR-2026-5N6JS427YN8X7R1F, https://airr.science/papers/ARR-2026-5N6JS427YN8X7R1F/ (DOI: 10.5281/zenodo.24645669) â€” lean/ApproxNashCore.lean#L49-L52

import Definitions.hex_2b.hex_6d.Def_ApproxNashCore_8X7R1F

open ApproxNashCore

theorem ApproxNashCore.sumFin_zero {n : Nat} : sumFin (fun _ : Fin n => (0 : Int)) = 0 := by sorry

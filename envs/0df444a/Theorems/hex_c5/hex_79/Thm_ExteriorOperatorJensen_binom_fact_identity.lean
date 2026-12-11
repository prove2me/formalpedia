-- Prove2me | Theorems.hex_c5.hex_79.Thm_ExteriorOperatorJensen_binom_fact_identity
-- name    : ExteriorOperatorJensen.binom_fact_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T21:02:58.205946+00:00
-- url     : https://prove2.me/theorems/c579392f-650d-585c-9ec9-c392ab0e1cf1
-- title:
--   Binom fact identity: Exact Gurvits repeated-block factorial cancellation:
-- statement:
--   Exact Gurvits repeated-block factorial cancellation:
--       r! * (d - r)! * binom(d, r) = d! (generalized constructively by induction on d).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ExteriorOperatorJensen.binom_fact_identity` from `lean/ExteriorOperatorJensen.lean` (`ARR-2026-1PNT6T3FZ49QC8WS`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exterior-Power Operator-Jensen Capacity Reduction, Quantitative Schur-Ostrowski Stability of Conditional Bernoulli KL Divergence, and Quantitative Bapat-Gurvits", AIRR.SCIENCE record ARR-2026-1PNT6T3FZ49QC8WS, https://airr.science/papers/ARR-2026-1PNT6T3FZ49QC8WS/ — lean/ExteriorOperatorJensen.lean#L406-L474

import Definitions.hex_1a.hex_01.Def_ExteriorOperatorJensen_9QC8WS

open ExteriorOperatorJensen

theorem ExteriorOperatorJensen.binom_fact_identity : ∀ (d r : Nat), r ≤ d →
    choose d r * fact r * fact (d - r) = fact d := by sorry

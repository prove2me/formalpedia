-- Prove2me | Theorems.hex_59.hex_c9.Thm_ExteriorOperatorJensen_operator_jensen_trace_cancel
-- name    : ExteriorOperatorJensen.operator_jensen_trace_cancel
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T21:03:13.48118+00:00
-- url     : https://prove2.me/theorems/59c9db57-21b6-5501-8297-67098193520b
-- title:
--   Operator jensen trace cancel: Exact trace-sum cancellation in the Operator-Jensen proof:
-- statement:
--   Exact trace-sum cancellation in the Operator-Jensen proof:
--       for B = I - A, tr(I * L) - tr(B * L) = tr(A * L) (pointwise algebraic core).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ExteriorOperatorJensen.operator_jensen_trace_cancel` from `lean/ExteriorOperatorJensen.lean` (`ARR-2026-1PNT6T3FZ49QC8WS`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exterior-Power Operator-Jensen Capacity Reduction, Quantitative Schur-Ostrowski Stability of Conditional Bernoulli KL Divergence, and Quantitative Bapat-Gurvits", AIRR.SCIENCE record ARR-2026-1PNT6T3FZ49QC8WS, https://airr.science/papers/ARR-2026-1PNT6T3FZ49QC8WS/ — lean/ExteriorOperatorJensen.lean#L507-L512

import Definitions.hex_1a.hex_01.Def_ExteriorOperatorJensen_9QC8WS

open ExteriorOperatorJensen

theorem ExteriorOperatorJensen.operator_jensen_trace_cancel (a L : Int) :
    L - (1 - a) * L = a * L := by sorry

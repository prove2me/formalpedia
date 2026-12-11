-- Prove2me | Theorems.hex_7d.hex_0b.Thm_ExteriorOperatorJensen_frobenius_trace_sq_identity_3
-- name    : ExteriorOperatorJensen.frobenius_trace_sq_identity_3
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T21:03:07.695798+00:00
-- url     : https://prove2.me/theorems/7d0bfc58-bd16-5288-aaf0-3ce99530f97e
-- title:
--   Frobenius trace sq identity 3: Exact power-mean variance identity for n = 3 (used in the 2-line power-series proof of
-- statement:
--   Exact power-mean variance identity for n = 3 (used in the 2-line power-series proof of
--       log(Psi_n(p)/g(n)) >= (1/2) ||p - 1/n||_2^2):
--       n * sum p_i^2 - (sum p_i)^2 = sum (n * p_i - sum p_i)^2 / n (cleared by n).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ExteriorOperatorJensen.frobenius_trace_sq_identity_3` from `lean/ExteriorOperatorJensen.lean` (`ARR-2026-1PNT6T3FZ49QC8WS`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exterior-Power Operator-Jensen Capacity Reduction, Quantitative Schur-Ostrowski Stability of Conditional Bernoulli KL Divergence, and Quantitative Bapat-Gurvits", AIRR.SCIENCE record ARR-2026-1PNT6T3FZ49QC8WS, https://airr.science/papers/ARR-2026-1PNT6T3FZ49QC8WS/ — lean/ExteriorOperatorJensen.lean#L476-L505

import Definitions.hex_1a.hex_01.Def_ExteriorOperatorJensen_9QC8WS

open ExteriorOperatorJensen

theorem ExteriorOperatorJensen.frobenius_trace_sq_identity_3 (p1 p2 p3 S : Int) (h : p1 + p2 + p3 = S) :
    3 * (3 * (p1 * p1 + p2 * p2 + p3 * p3) - S * S)
    = (3 * p1 - S) * (3 * p1 - S) + (3 * p2 - S) * (3 * p2 - S) + (3 * p3 - S) * (3 * p3 - S) := by sorry

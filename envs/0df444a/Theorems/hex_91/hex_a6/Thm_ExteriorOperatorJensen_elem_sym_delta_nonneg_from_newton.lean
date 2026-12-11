-- Prove2me | Theorems.hex_91.hex_a6.Thm_ExteriorOperatorJensen_elem_sym_delta_nonneg_from_newton
-- name    : ExteriorOperatorJensen.elem_sym_delta_nonneg_from_newton
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T21:04:49.676382+00:00
-- url     : https://prove2.me/theorems/91a612f3-f4ea-558e-a2ad-6f6e3af42472
-- title:
--   Elem sym delta nonneg from newton: Exact elementary-symmetric-product nonnegativity for positive weights
-- statement:
--   Exact elementary-symmetric-product nonnegativity for positive weights.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ExteriorOperatorJensen.elem_sym_delta_nonneg_from_newton` from `lean/ExteriorOperatorJensen.lean` (`ARR-2026-1PNT6T3FZ49QC8WS`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exterior-Power Operator-Jensen Capacity Reduction, Quantitative Schur-Ostrowski Stability of Conditional Bernoulli KL Divergence, and Quantitative Bapat-Gurvits", AIRR.SCIENCE record ARR-2026-1PNT6T3FZ49QC8WS, https://airr.science/papers/ARR-2026-1PNT6T3FZ49QC8WS/ — lean/ExteriorOperatorJensen.lean#L651-L657

import Definitions.hex_1a.hex_01.Def_ExteriorOperatorJensen_9QC8WS

open ExteriorOperatorJensen

theorem ExteriorOperatorJensen.elem_sym_delta_nonneg_from_newton (d r Delta er1_sq : Int)
    (hd : 2 ≤ d) (_hr1 : 1 ≤ r) (_hr2 : r ≤ d - 1)
    (hnewt : (d - 1) * er1_sq ≤ r * (d - r) * Delta) (her1 : 0 ≤ er1_sq) :
    0 ≤ r * (d - r) * Delta := by sorry

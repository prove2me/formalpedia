-- Prove2me | Theorems.hex_b5.hex_df.Thm_QuantumMetrologyGeometry_fujiwara_imai_sql_dominance_all_channels
-- name    : QuantumMetrologyGeometry.fujiwara_imai_sql_dominance_all_channels
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:23:38.999093+00:00
-- url     : https://prove2.me/theorems/b5df2b48-c5a4-5f15-9b61-ac5e4cda91ad
-- title:
--   Fujiwara imai sql dominance all channels (ARR-2026-3PSD38YBAW8BRT3Q)
-- statement:
--   Formalized theorem `QuantumMetrologyGeometry.fujiwara_imai_sql_dominance_all_channels` from **Exact Multiparameter Quantum Metrology, Spectral Incompatibility Ceilings, and Finite-N Channel-Extension Geometry** (`ARR-2026-3PSD38YBAW8BRT3Q`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/QuantumMetrologyGeometry.lean` (`ARR-2026-3PSD38YBAW8BRT3Q`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Multiparameter Quantum Metrology, Spectral Incompatibility Ceilings, and Finite-N Channel-Extension Geometry", AIRR.SCIENCE record ARR-2026-3PSD38YBAW8BRT3Q, https://airr.science/papers/ARR-2026-3PSD38YBAW8BRT3Q/ — src/lean/QuantumMetrologyGeometry.lean#L323-L349

import Definitions.hex_e9.hex_f2.Def_QuantumMetrologyGeometry_8BRT3Q

open QuantumMetrologyGeometry

theorem QuantumMetrologyGeometry.fujiwara_imai_sql_dominance_all_channels
    (N a b : Int) (hN : 1 ≤ N) (ha : 0 < a) (hab : a < b) :
    -- (1) Erasure: N^2*(b-a)/(b+(N-1)*a) < N*(b-a)/a
    N * N * (b - a) * a < N * (b - a) * (b + (N - 1) * a) ∧
    -- (2) Dephasing: N^2*a^2/(b^2+(N-1)*(b^2-a^2)) < N*a^2/(b^2-a^2)
    N * N * (a * a) * (b * b - a * a) < N * (a * a) * (b * b + (N - 1) * (b * b - a * a)) ∧
    -- (3) Qubit Depolarizing: 2N^2 s^2 / ((1+s) + (N-1)(1-s)(1+2s)) < 2N s^2 / ((1-s)(1+2s))
    N * (b - a) * (b + 2 * a) < b * (b + a) + (N - 1) * (b - a) * (b + 2 * a) ∧
    -- (4) Amplitude Damping: 4*N^2*(b-a)/(4*b+(N-4)*a) < 4*N*(b-a)/a
    4 * N * N * (b - a) * a < 4 * N * (b - a) * (4 * b + (N - 4) * a) := by sorry

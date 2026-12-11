-- Prove2me | Theorems.hex_76.hex_32.Thm_QuantumEpidemiology_T33_rabi_root_bracketing
-- name    : QuantumEpidemiology.T33_rabi_root_bracketing
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T02:20:31.844032+00:00
-- url     : https://prove2.me/theorems/76324671-5236-5767-b825-78be8399de7a
-- title:
--   T33 rabi root bracketing: T33: Exact bracketing of the unique real dominant Rabi eigenvalue mu_0 in (c/2, c):
-- statement:
--   T33: Exact bracketing of the unique real dominant Rabi eigenvalue mu_0 in (c/2, c):
--       Evaluated at mu = c/2 (scaled by 8): 8 * P(c/2) = -c^3 < 0.
--       Evaluated at mu = c (scaled by 2): 2 * P(c) = c * w^2 > 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumEpidemiology.T33_rabi_root_bracketing` from `lean/QuantumEpidemiology.lean` (`ARR-2026-00J5KCDCPB8E9BAN`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Quantum Epidemiology: Exact Determinantal Final-Size Laws, Quantum Braess Vaccination Paradox, Spectral Water-Filling Herd Immunity, and Multi-W", AIRR.SCIENCE record ARR-2026-00J5KCDCPB8E9BAN, https://airr.science/papers/ARR-2026-00J5KCDCPB8E9BAN/ — lean/QuantumEpidemiology.lean#L524-L535

theorem QuantumEpidemiology.T33_rabi_root_bracketing (c w : Int) (hc : 0 < c) (hw : 0 < w) :
    (c * c * c - 2 * c * c * c + 4 * c * (w * w) - 4 * c * (w * w) < 0) ∧
    (0 < 2 * (c * c * c) - 2 * (c * c * c) + 2 * c * (w * w) - c * (w * w)) := by sorry

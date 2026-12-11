-- Prove2me | Theorems.hex_4c.hex_30.Thm_QuantumCoherenceGeometry_conference_state_advantage_ratio_parity
-- name    : QuantumCoherenceGeometry.conference_state_advantage_ratio_parity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T12:22:12.609623+00:00
-- url     : https://prove2.me/theorems/4c307ee3-cca1-5bd8-8c2b-8114fc5e7be8
-- title:
--   Conference state advantage ratio parity: Theorem 16 (Thm 4.1b): Quantified strict odd-below-even parity separation
-- statement:
--   Theorem 16 (Thm 4.1b): Quantified strict odd-below-even parity separation
--       of squared DIO-vs.-SIO advantage ratios: given e_even^2 = (d - 1)*s_even^2
--       and d*e_odd^2 = (d - 1)^2*s_odd^2 (d >= 3, s_even > 0, s_odd > 0), proves
--       strictly e_odd^2 * s_even^2 < e_even^2 * s_odd^2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumCoherenceGeometry.conference_state_advantage_ratio_parity` from `src/lean/QuantumCoherenceGeometry.lean` (`ARR-2026-4JA8XQYJN39N6VKB`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Coherence Resource-Theory Geometry: Conference-Matrix MIO/DIO l1-Amplification Laws, Real-vs.-Complex Separations, 1-vs.-0 DIO/SIO Distillation Ga", AIRR.SCIENCE record ARR-2026-4JA8XQYJN39N6VKB, https://airr.science/papers/ARR-2026-4JA8XQYJN39N6VKB/ — src/lean/QuantumCoherenceGeometry.lean#L319-L340

theorem QuantumCoherenceGeometry.conference_state_advantage_ratio_parity (d ee eo se so : Int)
    (hd : 3 ≤ d) (hse : 0 < se) (hso : 0 < so)
    (heven : ee * ee = (d - 1) * (se * se))
    (hodd : d * (eo * eo) = (d - 1) * (d - 1) * (so * so)) :
    (eo * eo) * (se * se) < (ee * ee) * (so * so) := by sorry

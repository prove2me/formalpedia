-- Prove2me | Theorems.hex_be.hex_d9.Thm_QuantumEpidemiology_T13_antizeno_threshold_exact
-- name    : QuantumEpidemiology.T13_antizeno_threshold_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T02:18:15.388435+00:00
-- url     : https://prove2.me/theorems/bed93773-cef2-554d-b3b8-ede33cb0a0e7
-- title:
--   T13 antizeno threshold exact: T13: Exact Anti-Zeno escape threshold:
-- statement:
--   T13: Exact Anti-Zeno escape threshold:
--       at gp_esc * (bs - d*g) = d * g * g, we have R0_Q(gp_esc) = 1, i.e. bs * gp_esc = d * g * (g + gp_esc).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumEpidemiology.T13_antizeno_threshold_exact` from `lean/QuantumEpidemiology.lean` (`ARR-2026-00J5KCDCPB8E9BAN`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Quantum Epidemiology: Exact Determinantal Final-Size Laws, Quantum Braess Vaccination Paradox, Spectral Water-Filling Herd Immunity, and Multi-W", AIRR.SCIENCE record ARR-2026-00J5KCDCPB8E9BAN, https://airr.science/papers/ARR-2026-00J5KCDCPB8E9BAN/ — lean/QuantumEpidemiology.lean#L248-L257

theorem QuantumEpidemiology.T13_antizeno_threshold_exact (bs d g gp : Int)
    (hth : gp * (bs - d * g) = d * g * g) :
    bs * gp = d * g * (g + gp) := by sorry

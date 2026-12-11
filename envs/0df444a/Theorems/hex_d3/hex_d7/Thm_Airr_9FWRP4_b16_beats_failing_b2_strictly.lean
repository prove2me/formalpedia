-- Prove2me | Theorems.hex_d3.hex_d7.Thm_Airr_9FWRP4_b16_beats_failing_b2_strictly
-- name    : Airr_9FWRP4.b16_beats_failing_b2_strictly
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T00:26:14.26562+00:00
-- url     : https://prove2.me/theorems/d3d712ee-7cb1-5cbd-9722-61b3a14cd04d
-- title:
--   B16 beats failing b2 strictly: Theorem 5 (Exact B_16 vs. B_2 / B_4 / 1-Link Crossover Criterion):
-- statement:
--   Theorem 5 (Exact B_16 vs. B_2 / B_4 / 1-Link Crossover Criterion):
--     In cleared integer form (N_k / D_k = alpha_{B_k}), B_16 certifies (< 1) and simultaneously
--     strictly outperforms B_2, B_4, and 1-link (which all fail >= 1) iff
--       N_16 < D_16, D_2 <= N_2, D_4 <= N_4, S <= A_1.
--     Then in particular N_16 * D_2 < D_16 * N_2 (since N_16 * D_2 < D_16 * D_2 <= D_16 * N_2).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_9FWRP4.b16_beats_failing_b2_strictly` from `src/lean/Core.lean` (`ARR-2026-6YX4SVNST39FWRP4`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Physical SU(3) Multi-Block (B_2, B_4, B_16) Heat-Bath Stein Certification on Four-Dimensional D_4: Exact L=2 Character Hypercontractivity, Integrated-Stein Oper", AIRR.SCIENCE record ARR-2026-6YX4SVNST39FWRP4, https://airr.science/papers/ARR-2026-6YX4SVNST39FWRP4/ — src/lean/Core.lean#L95-L110

theorem Airr_9FWRP4.b16_beats_failing_b2_strictly
    (N16 D16 N2 D2 : Nat)
    (h_pos : 0 < D2)
    (h_b16 : N16 < D16)
    (h_b2 : D2 ≤ N2) :
    N16 * D2 < D16 * N2 := by sorry

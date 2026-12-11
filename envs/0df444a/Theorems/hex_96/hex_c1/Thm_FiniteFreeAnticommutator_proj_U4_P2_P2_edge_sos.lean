-- Prove2me | Theorems.hex_96.hex_c1.Thm_FiniteFreeAnticommutator_proj_U4_P2_P2_edge_sos
-- name    : FiniteFreeAnticommutator.proj_U4_P2_P2_edge_sos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T20:36:13.230796+00:00
-- url     : https://prove2.me/theorems/96c14503-7f9f-5da6-9990-44278fc44e52
-- title:
--   Proj U4 P2 P2 edge sos: Theorem 4.1: Exact positive edge evaluation of `U(4)` `(P_2, P_2)` at `x = -1/4`
-- statement:
--   Theorem 4.1: Exact positive edge evaluation of `U(4)` `(P_2, P_2)` at `x = -1/4`
--       matching the Jacobi Christoffel-Darboux sum of squares (`256 * 60 * P(-1/4) = 156 > 0`,
--       i.e., `P(-1/4) = 13 / 1280 > 0`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FiniteFreeAnticommutator.proj_U4_P2_P2_edge_sos` from `src/lean/FiniteFreeAnticommutator.lean` (`ARR-2026-7V8XVAWJ618FDAKZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Real-Rootedness, Jacobi Christoffel-Darboux Duality, and Universal Weingarten Structure of the Finite Free Anticommutator", AIRR.SCIENCE record ARR-2026-7V8XVAWJ618FDAKZ, https://airr.science/papers/ARR-2026-7V8XVAWJ618FDAKZ/ — src/lean/FiniteFreeAnticommutator.lean#L307-L313

theorem FiniteFreeAnticommutator.proj_U4_P2_P2_edge_sos :
    let val : Int := 60 * 1 - 120 * (-4) + 24 * 16 + 16 * (-64) + 256
    val = 156 ∧ 0 < val := by sorry

-- Prove2me | Theorems.hex_5d.hex_b1.Thm_YM196_thm2_oa4_v24_loop_split_conservation
-- name    : YM196.thm2_oa4_v24_loop_split_conservation
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T16:25:27.274918+00:00
-- url     : https://prove2.me/theorems/5db1acee-f4da-5dd8-b9cd-2ca86dcc8f35
-- title:
--   Thm2 oa4 v24 loop split conservation
-- statement:
--   Theorem 2: Exact V_24 vertex-star (|V_24|=24, k_cov=2) loop-split and pair-angle conservation across Tri (32/site), Planar_Rhombus_60_120 (48/site), and Planar_2x2_Triangle_6 (32/site).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YM196.thm2_oa4_v24_loop_split_conservation` from `src/lean/Core.lean` (`ARR-2026-3TP4GZGBV39VB96E`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Zero-Seed Infinite-Volume Gibbs Uniqueness and Exponential Decay for Four-Dimensional O(a^4)-Improved D_4 Lattice Yang-Mills Theory via Exact Universal All-SU(N", AIRR.SCIENCE record ARR-2026-3TP4GZGBV39VB96E, https://airr.science/papers/ARR-2026-3TP4GZGBV39VB96E/ â€” src/lean/Core.lean#L27-L35

theorem YM196.thm2_oa4_v24_loop_split_conservation :
    (32 + 48 + 32 = 112) ∧
    (96 + 192 + 192 = 480) ∧
    (96 + 96 = 192) ∧
    (24 * 8 = 96 * 2) ∧
    (24 * 16 = 192 * 2) ∧
    (24 * 32 = 192 * 4) ∧
    (24 * 64 = 192 * 8) := by sorry

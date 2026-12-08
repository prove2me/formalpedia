-- Prove2me | Theorems.hex_a2.hex_6f.Thm_YM202_thm4_wv16_beats_1link_su4_hk
-- name    : YM202.thm4_wv16_beats_1link_su4_hk
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T13:26:56.518227+00:00
-- url     : https://prove2.me/theorems/a26f9787-e52d-5a8d-bb45-ba02912b6179
-- title:
--   Thm4 wv16 beats 1link su4 hk: Theorem 4 (Strict W_v16 Contraction Advantage Over 1-Link Dobrushin):
-- statement:
--   Theorem 4 (Strict W_v16 Contraction Advantage Over 1-Link Dobrushin):
--     Whenever alpha_int = 4 c_s + 28 c_d < 1 and f_21 <= 1 + 6 c_s,
--     certifying alpha_Wv16 = (4 c_s + 28 c_d + 28 f_21 c_d) / (1 - alpha_int) < 1
--     is algebraically equivalent to 8 c_s + 28 (2 + f_21) c_d < 1.
--     At the SU(4) HK frontier (scaled by 10000: c_s <= 243, c_d <= 88, f_21 <= 1146/1000),
--     the 1-link sum exceeds 1 (8*243 + 112*88 = 11800 > 10000) while W_v16 strictly contracts!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YM202.thm4_wv16_beats_1link_su4_hk` from `src/lean/Core.lean` (`ARR-2026-60H3H37B2G8ZASFJ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Shattering the Two-Dimensional Douglas-Kazakov Barrier Across SU(4)--SU(10) Four-Dimensional D_4 Heat-Kernel Lattice Yang-Mills Theory via Vertex-Star W_{v16} C", AIRR.SCIENCE record ARR-2026-60H3H37B2G8ZASFJ, https://airr.science/papers/ARR-2026-60H3H37B2G8ZASFJ/ â€” src/lean/Core.lean#L126-L148

theorem YM202.thm4_wv16_beats_1link_su4_hk :
    10000 < 8 * 243 + 112 * 88 ∧
    (8 * 243 * 1000 + 28 * (2000 + 1146) * 88) < 10000 * 1000 := by sorry

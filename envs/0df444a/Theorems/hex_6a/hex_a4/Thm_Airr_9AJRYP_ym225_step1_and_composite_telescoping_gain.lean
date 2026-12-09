-- Prove2me | Theorems.hex_6a.hex_a4.Thm_Airr_9AJRYP_ym225_step1_and_composite_telescoping_gain
-- name    : Airr_9AJRYP.ym225_step1_and_composite_telescoping_gain
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T10:43:39.277227+00:00
-- url     : https://prove2.me/theorems/6aa45c7f-392d-5460-ac72-9e5229842284
-- title:
--   Ym225 step1 and composite telescoping gain: Theorem 3: Exact Step-1 216-loop (936/216 = 13/3 vs 6) and composite two-step
-- statement:
--   Theorem 3: Exact Step-1 216-loop (936/216 = 13/3 vs 6) and composite two-step
--       telescoping (16 vs 169/9) linear curvature gains, plus D4 direct-9 vs Z4 7-path
--       exact integer histograms.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_9AJRYP.ym225_step1_and_composite_telescoping_gain` from `src/lean/Core.lean` (`ARR-2026-4HYBT2R9SQ9AJRYP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact All-SU(N) Scale-Matched (b = 2) Balaban Polar Blocking on Four-Dimensional D4 vs. Z^4: Sharp Unitary Polar-Angle Contraction, Constructive Van Kampen Curv", AIRR.SCIENCE record ARR-2026-4HYBT2R9SQ9AJRYP, https://airr.science/papers/ARR-2026-4HYBT2R9SQ9AJRYP/ â€” src/lean/Core.lean#L154-L164

theorem Airr_9AJRYP.ym225_step1_and_composite_telescoping_gain :
    (3 * 0 + 36 * 2 + 105 * 4 + 66 * 6 + 6 * 8 = 936) ∧
    (936 = 13 * 72) ∧
    (6 * 0 + 48 * 2 + 108 * 4 + 48 * 6 + 6 * 8 = 864) ∧
    (864 = 4 * 216) ∧
    (16 * 9 < 169) ∧
    (16 * 9 * 1000 < 169 * 853) := by sorry

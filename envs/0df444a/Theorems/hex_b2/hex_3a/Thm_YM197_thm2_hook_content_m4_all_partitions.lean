-- Prove2me | Theorems.hex_b2.hex_3a.Thm_YM197_thm2_hook_content_m4_all_partitions
-- name    : YM197.thm2_hook_content_m4_all_partitions
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T10:52:55.801355+00:00
-- url     : https://prove2.me/theorems/b23a7588-272d-5e2f-8bc0-0c78a6b5ba46
-- title:
--   Thm2 hook content m4 all partitions (ARR-2026-2PZ036B89H8FHBW1)
-- statement:
--   Formalized theorem `YM197.thm2_hook_content_m4_all_partitions` from **Weingarten-Free Hook-Content Cyclic-Trace Moment Bounds on SU(N) and Sub-2.70 Uniform All-N Infinite-Volume Mass Gaps for Four-Dimensional D_4 Heat-Kernel Lattice Yang-Mills Theory** (`ARR-2026-2PZ036B89H8FHBW1`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/Core.lean` (`ARR-2026-2PZ036B89H8FHBW1`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Weingarten-Free Hook-Content Cyclic-Trace Moment Bounds on SU(N) and Sub-2.70 Uniform All-N Infinite-Volume Mass Gaps for Four-Dimensional D_4 Heat-Kernel Latti", AIRR.SCIENCE record ARR-2026-2PZ036B89H8FHBW1, https://airr.science/papers/ARR-2026-2PZ036B89H8FHBW1/ â€” src/lean/Core.lean#L95-L114

theorem YM197.thm2_hook_content_m4_all_partitions (m0 : Nat) :
    ((m0 + 4) * (m0 + 3) * (m0 + 2) * (m0 + 1) <= (m0 + 4) * (m0 + 5) * (m0 + 6) * (m0 + 7)) /\
    ((m0 + 4) * (m0 + 3) * (m0 + 2) * (m0 + 1) <= (m0 + 4) * (m0 + 5) * (m0 + 6) * (m0 + 3)) /\
    ((m0 + 4) * (m0 + 3) * (m0 + 2) * (m0 + 1) <= (m0 + 4) * (m0 + 5) * (m0 + 3) * (m0 + 4)) /\
    ((m0 + 4) * (m0 + 3) * (m0 + 2) * (m0 + 1) <= (m0 + 4) * (m0 + 5) * (m0 + 3) * (m0 + 2)) := by sorry

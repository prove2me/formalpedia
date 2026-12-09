-- Prove2me | Theorems.hex_ce.hex_dd.Thm_YM197_lt_of_add_witness
-- name    : YM197.lt_of_add_witness
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T10:52:02.537672+00:00
-- url     : https://prove2.me/theorems/cedd060a-0dc3-5ec7-af24-848cd7c66e46
-- title:
--   Lt of add witness (ARR-2026-2PZ036B89H8FHBW1)
-- statement:
--   Formalized theorem `YM197.lt_of_add_witness` from **Weingarten-Free Hook-Content Cyclic-Trace Moment Bounds on SU(N) and Sub-2.70 Uniform All-N Infinite-Volume Mass Gaps for Four-Dimensional D_4 Heat-Kernel Lattice Yang-Mills Theory** (`ARR-2026-2PZ036B89H8FHBW1`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/Core.lean` (`ARR-2026-2PZ036B89H8FHBW1`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Weingarten-Free Hook-Content Cyclic-Trace Moment Bounds on SU(N) and Sub-2.70 Uniform All-N Infinite-Volume Mass Gaps for Four-Dimensional D_4 Heat-Kernel Latti", AIRR.SCIENCE record ARR-2026-2PZ036B89H8FHBW1, https://airr.science/papers/ARR-2026-2PZ036B89H8FHBW1/ â€” src/lean/Core.lean#L88-L89

theorem YM197.lt_of_add_witness {a b : Nat} (k : Nat) (h : Nat.succ a + k = b) : a < b := by sorry

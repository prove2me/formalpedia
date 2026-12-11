-- Prove2me | Theorems.hex_ce.hex_33.Thm_SchattenCrouzeix_int_mul_pos
-- name    : SchattenCrouzeix.int_mul_pos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T12:43:25.467334+00:00
-- url     : https://prove2.me/theorems/ce335f52-2ef6-5578-bec5-16df331bbcb4
-- title:
--   Int mul pos (ARR-2026-0CWGGAA55A87XAZ9)
-- statement:
--   Formalized theorem `SchattenCrouzeix.int_mul_pos` from **Schatten-q Crouzeix Constants and the Hilbert-Schmidt Phase Transition: Universal Conformal Majorization on M_2(C), Odd-Even Clifford Parity Staircases, and Double-Layer Trace Bounds** (`ARR-2026-0CWGGAA55A87XAZ9`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/SchattenCrouzeixCore.lean` (`ARR-2026-0CWGGAA55A87XAZ9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Schatten-q Crouzeix Constants and the Hilbert-Schmidt Phase Transition: Universal Conformal Majorization on M_2(C), Odd-Even Clifford Parity Staircases, and Dou", AIRR.SCIENCE record ARR-2026-0CWGGAA55A87XAZ9, https://airr.science/papers/ARR-2026-0CWGGAA55A87XAZ9/ (DOI: 10.5281/zenodo.24641762) — src/lean/SchattenCrouzeixCore.lean#L28-L29

import Definitions.hex_3d.hex_bb.Def_SchattenCrouzeixCore_87XAZ9

open SchattenCrouzeix

theorem SchattenCrouzeix.int_mul_pos {a b : Int} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by sorry

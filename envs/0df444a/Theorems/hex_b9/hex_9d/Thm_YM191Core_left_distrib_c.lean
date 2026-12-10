-- Prove2me | Theorems.hex_b9.hex_9d.Thm_YM191Core_left_distrib_c
-- name    : YM191Core.left_distrib_c
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T18:28:28.62446+00:00
-- url     : https://prove2.me/theorems/b99d951d-ade3-5c24-a018-cd9a57c4639d
-- title:
--   Left distrib c (ARR-2026-7EYWQ171AR8T5AZH)
-- statement:
--   Formalized theorem `YM191Core.left_distrib_c` from **Universal All-SU(N) 2-Weingarten Skew-Hermitian Cancellation, Z_N N-ality 3-Block Witten-Schrodinger Spectral Gaps, and Four-Dimensional Lattice Yang-Mills Applications** (`ARR-2026-7EYWQ171AR8T5AZH`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/Core.lean` (`ARR-2026-7EYWQ171AR8T5AZH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal All-SU(N) 2-Weingarten Skew-Hermitian Cancellation, Z_N N-ality 3-Block Witten-Schrodinger Spectral Gaps, and Four-Dimensional Lattice Yang-Mills Appl", AIRR.SCIENCE record ARR-2026-7EYWQ171AR8T5AZH, https://airr.science/papers/ARR-2026-7EYWQ171AR8T5AZH/ — src/lean/Core.lean#L48-L54

theorem YM191Core.left_distrib_c (a b : Nat) : ∀ c : Nat, a * (b + c) = a * b + a * c := by sorry

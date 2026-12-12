-- Prove2me | Theorems.hex_81.hex_cc.Thm_WalshScramble_binom_symm
-- name    : WalshScramble.binom_symm
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T01:33:28.330429+00:00
-- url     : https://prove2.me/theorems/81cc5358-a28c-5b0f-a72e-65ce586bace4
-- title:
--   Binom symm (ARR-2026-0F6MXGVEAH9YJ8AT)
-- statement:
--   Formalized theorem `WalshScramble.binom_symm` from **Walsh-Hadamard Hyperplane Separators and Sub-Volume Collapse of Scramble Number and Screewidth on Hypercubes and Cartesian Powers** (`ARR-2026-0F6MXGVEAH9YJ8AT`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/WalshScrambleCore.lean` (`ARR-2026-0F6MXGVEAH9YJ8AT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Walsh-Hadamard Hyperplane Separators and Sub-Volume Collapse of Scramble Number and Screewidth on Hypercubes and Cartesian Powers", AIRR.SCIENCE record ARR-2026-0F6MXGVEAH9YJ8AT, https://airr.science/papers/ARR-2026-0F6MXGVEAH9YJ8AT/ (DOI: 10.5281/zenodo.24641733) — src/lean/WalshScrambleCore.lean#L646-L667

import Definitions.hex_20.hex_23.Def_WalshScrambleCore_9YJ8AT

open WalshScramble

theorem WalshScramble.binom_symm (n k : Nat) (hk : k ≤ n) : binom n k = binom n (n - k) := by sorry

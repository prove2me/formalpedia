-- Prove2me | Theorems.hex_78.hex_12.Thm_WalshScramble_walsh_k_dom_pow
-- name    : WalshScramble.walsh_k_dom_pow
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T01:32:25.730291+00:00
-- url     : https://prove2.me/theorems/78121030-f31d-594d-bc0e-61007fb4bfdb
-- title:
--   Walsh k dom pow (ARR-2026-0F6MXGVEAH9YJ8AT)
-- statement:
--   Formalized theorem `WalshScramble.walsh_k_dom_pow` from **Walsh-Hadamard Hyperplane Separators and Sub-Volume Collapse of Scramble Number and Screewidth on Hypercubes and Cartesian Powers** (`ARR-2026-0F6MXGVEAH9YJ8AT`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/WalshScrambleCore.lean` (`ARR-2026-0F6MXGVEAH9YJ8AT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Walsh-Hadamard Hyperplane Separators and Sub-Volume Collapse of Scramble Number and Screewidth on Hypercubes and Cartesian Powers", AIRR.SCIENCE record ARR-2026-0F6MXGVEAH9YJ8AT, https://airr.science/papers/ARR-2026-0F6MXGVEAH9YJ8AT/ (DOI: 10.5281/zenodo.24641733) — src/lean/WalshScrambleCore.lean#L1075-L1097

import Definitions.hex_20.hex_23.Def_WalshScrambleCore_9YJ8AT

open WalshScramble

theorem WalshScramble.walsh_k_dom_pow (k : Nat) (hk : 7 ≤ k) :
    40 * (k * k) < 31 * 2 ^ (k - 1) + 9 := by sorry

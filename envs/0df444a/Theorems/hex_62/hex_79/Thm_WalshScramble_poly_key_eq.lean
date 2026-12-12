-- Prove2me | Theorems.hex_62.hex_79.Thm_WalshScramble_poly_key_eq
-- name    : WalshScramble.poly_key_eq
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T01:32:08.618594+00:00
-- url     : https://prove2.me/theorems/62797c1f-d764-54fc-9c8c-d9e0572b786b
-- title:
--   Poly key eq: Elementary polynomial key identity: `(2m + 1)^2 * (3m + 4) + m = 4 * (m + 1)^2 * (3m + 1)`
-- statement:
--   Elementary polynomial key identity: `(2m + 1)^2 * (3m + 4) + m = 4 * (m + 1)^2 * (3m + 1)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `WalshScramble.poly_key_eq` from `src/lean/WalshScrambleCore.lean` (`ARR-2026-0F6MXGVEAH9YJ8AT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Walsh-Hadamard Hyperplane Separators and Sub-Volume Collapse of Scramble Number and Screewidth on Hypercubes and Cartesian Powers", AIRR.SCIENCE record ARR-2026-0F6MXGVEAH9YJ8AT, https://airr.science/papers/ARR-2026-0F6MXGVEAH9YJ8AT/ (DOI: 10.5281/zenodo.24641733) — src/lean/WalshScrambleCore.lean#L734-L782

import Definitions.hex_20.hex_23.Def_WalshScrambleCore_9YJ8AT

open WalshScramble

theorem WalshScramble.poly_key_eq (m : Nat) :
    (2 * m + 1) * (2 * m + 1) * (3 * m + 4) + m = 4 * ((m + 1) * (m + 1)) * (3 * m + 1) := by sorry

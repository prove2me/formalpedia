-- Prove2me | Theorems.hex_a3.hex_9d.Thm_WalshScramble_testBit_xor_sign
-- name    : WalshScramble.testBit_xor_sign
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T01:31:43.294205+00:00
-- url     : https://prove2.me/theorems/a39da780-08aa-53a6-94c9-21c64470d4ab
-- title:
--   Test Bit xor sign (ARR-2026-0F6MXGVEAH9YJ8AT)
-- statement:
--   Formalized theorem `WalshScramble.testBit_xor_sign` from **Walsh-Hadamard Hyperplane Separators and Sub-Volume Collapse of Scramble Number and Screewidth on Hypercubes and Cartesian Powers** (`ARR-2026-0F6MXGVEAH9YJ8AT`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/WalshScrambleCore.lean` (`ARR-2026-0F6MXGVEAH9YJ8AT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Walsh-Hadamard Hyperplane Separators and Sub-Volume Collapse of Scramble Number and Screewidth on Hypercubes and Cartesian Powers", AIRR.SCIENCE record ARR-2026-0F6MXGVEAH9YJ8AT, https://airr.science/papers/ARR-2026-0F6MXGVEAH9YJ8AT/ (DOI: 10.5281/zenodo.24641733) — src/lean/WalshScrambleCore.lean#L453-L458

import Definitions.hex_20.hex_23.Def_WalshScrambleCore_9YJ8AT

open WalshScramble

theorem WalshScramble.testBit_xor_sign (α τ j : Nat) :
    walshChar j (α ^^^ τ) = walshChar j α * walshChar j τ := by sorry

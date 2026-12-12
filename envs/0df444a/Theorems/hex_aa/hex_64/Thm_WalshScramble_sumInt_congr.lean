-- Prove2me | Theorems.hex_aa.hex_64.Thm_WalshScramble_sumInt_congr
-- name    : WalshScramble.sumInt_congr
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T01:31:04.763177+00:00
-- url     : https://prove2.me/theorems/aa6420f1-e8b4-507e-8695-b1469c695d78
-- title:
--   Sum Int congr (ARR-2026-0F6MXGVEAH9YJ8AT)
-- statement:
--   Formalized theorem `WalshScramble.sumInt_congr` from **Walsh-Hadamard Hyperplane Separators and Sub-Volume Collapse of Scramble Number and Screewidth on Hypercubes and Cartesian Powers** (`ARR-2026-0F6MXGVEAH9YJ8AT`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/WalshScrambleCore.lean` (`ARR-2026-0F6MXGVEAH9YJ8AT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Walsh-Hadamard Hyperplane Separators and Sub-Volume Collapse of Scramble Number and Screewidth on Hypercubes and Cartesian Powers", AIRR.SCIENCE record ARR-2026-0F6MXGVEAH9YJ8AT, https://airr.science/papers/ARR-2026-0F6MXGVEAH9YJ8AT/ (DOI: 10.5281/zenodo.24641733) — src/lean/WalshScrambleCore.lean#L182-L188

import Definitions.hex_20.hex_23.Def_WalshScrambleCore_9YJ8AT

open WalshScramble

theorem WalshScramble.sumInt_congr (m : Nat) (f g : Nat → Int) (h : ∀ i, i < m → f i = g i) :
    sumInt m f = sumInt m g := by sorry

-- Prove2me | Theorems.hex_7d.hex_eb.Thm_OV80_v2_two_pow_sub
-- name    : OV80.v2_two_pow_sub
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T13:15:03.138636+00:00
-- url     : https://prove2.me/theorems/7debce0f-224d-59f3-ac9a-c9798c1ef1a9
-- title:
--   V2 two pow sub (ARR-2026-64PSGFC54F9ZB9EM)
-- statement:
--   Formalized theorem `OV80.v2_two_pow_sub` from **2-Adic Binomial Inversion, Universal Dimension Sieves, and Exponential Quantum Speedup Separation for Perfect State Transfer on Distance-D Hypercube Graphs** (`ARR-2026-64PSGFC54F9ZB9EM`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/OV80_HypercubePST.lean` (`ARR-2026-64PSGFC54F9ZB9EM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "2-Adic Binomial Inversion, Universal Dimension Sieves, and Exponential Quantum Speedup Separation for Perfect State Transfer on Distance-D Hypercube Graphs", AIRR.SCIENCE record ARR-2026-64PSGFC54F9ZB9EM, https://airr.science/papers/ARR-2026-64PSGFC54F9ZB9EM/ — lean/OV80_HypercubePST.lean#L345-L362

import Definitions.hex_fa.hex_ea.Def_OV80_HypercubePST_9ZB9EM

open OV80

theorem OV80.v2_two_pow_sub (k d : Nat) (hd : d > 0) (hdlt : d < 2 ^ k) :
    v2 (2 ^ k - d) = v2 d := by sorry

-- Prove2me | Theorems.hex_6d.hex_a2.Thm_ModPHammingCapacity_barLambdaP3_fast
-- name    : ModPHammingCapacity.barLambdaP3_fast
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T22:16:45.177426+00:00
-- url     : https://prove2.me/theorems/6da2cfb6-0fa0-5096-9bb2-2c3d6c1969ef
-- title:
--   Bar Lambda P3 fast (ARR-2026-2DSFKCFZKS9KYBYH)
-- statement:
--   Formalized theorem `ModPHammingCapacity.barLambdaP3_fast` from **Walsh-Hadamard Diagonalization over F_p, Exact Modular Haemers Minrank, and Exponential Lovasz-Theta Separation for Mod-p Hamming Graphs** (`ARR-2026-2DSFKCFZKS9KYBYH`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/ModPHammingCapacity.lean` (`ARR-2026-2DSFKCFZKS9KYBYH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Walsh-Hadamard Diagonalization over F_p, Exact Modular Haemers Minrank, and Exponential Lovasz-Theta Separation for Mod-p Hamming Graphs", AIRR.SCIENCE record ARR-2026-2DSFKCFZKS9KYBYH, https://airr.science/papers/ARR-2026-2DSFKCFZKS9KYBYH/ — lean/ModPHammingCapacity.lean#L1838-L1865

import Definitions.hex_ed.hex_16.Def_ModPHammingCapacity_9KYBYH

open ModPHammingCapacity

theorem ModPHammingCapacity.barLambdaP3_fast (n k : Nat) :
    barLambdaP3 n k =
    -((-27 : Int) ^ (k / 6) *
      zwTrace (zwMul (zwPow (1, 1) ((n - k) % 6)) (zwPow (1, -1) (k % 6)))) / 3 := by sorry

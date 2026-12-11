-- Prove2me | Theorems.hex_97.hex_db.Thm_ModPHammingCapacity_int_sq_nonneg
-- name    : ModPHammingCapacity.int_sq_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T22:14:17.943376+00:00
-- url     : https://prove2.me/theorems/97dbb732-eede-5373-990e-f85f5d9ddaf7
-- title:
--   Int sq nonneg (ARR-2026-2DSFKCFZKS9KYBYH)
-- statement:
--   Formalized theorem `ModPHammingCapacity.int_sq_nonneg` from **Walsh-Hadamard Diagonalization over F_p, Exact Modular Haemers Minrank, and Exponential Lovasz-Theta Separation for Mod-p Hamming Graphs** (`ARR-2026-2DSFKCFZKS9KYBYH`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/ModPHammingCapacity.lean` (`ARR-2026-2DSFKCFZKS9KYBYH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Walsh-Hadamard Diagonalization over F_p, Exact Modular Haemers Minrank, and Exponential Lovasz-Theta Separation for Mod-p Hamming Graphs", AIRR.SCIENCE record ARR-2026-2DSFKCFZKS9KYBYH, https://airr.science/papers/ARR-2026-2DSFKCFZKS9KYBYH/ — lean/ModPHammingCapacity.lean#L1428-L1433

import Definitions.hex_ed.hex_16.Def_ModPHammingCapacity_9KYBYH

open ModPHammingCapacity

theorem ModPHammingCapacity.int_sq_nonneg (x : Int) : 0 ≤ x * x := by sorry

-- Prove2me | Theorems.hex_6d.hex_cd.Thm_ModPHammingCapacity_walshSign_bitCompl
-- name    : ModPHammingCapacity.walshSign_bitCompl
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T22:15:20.446354+00:00
-- url     : https://prove2.me/theorems/6dcdbc89-7996-5cb2-9fa2-25975328dd29
-- title:
--   Walsh Sign bit Compl (ARR-2026-2DSFKCFZKS9KYBYH)
-- statement:
--   Formalized theorem `ModPHammingCapacity.walshSign_bitCompl` from **Walsh-Hadamard Diagonalization over F_p, Exact Modular Haemers Minrank, and Exponential Lovasz-Theta Separation for Mod-p Hamming Graphs** (`ARR-2026-2DSFKCFZKS9KYBYH`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/ModPHammingCapacity.lean` (`ARR-2026-2DSFKCFZKS9KYBYH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Walsh-Hadamard Diagonalization over F_p, Exact Modular Haemers Minrank, and Exponential Lovasz-Theta Separation for Mod-p Hamming Graphs", AIRR.SCIENCE record ARR-2026-2DSFKCFZKS9KYBYH, https://airr.science/papers/ARR-2026-2DSFKCFZKS9KYBYH/ — lean/ModPHammingCapacity.lean#L1280-L1294

import Definitions.hex_ed.hex_16.Def_ModPHammingCapacity_9KYBYH

open ModPHammingCapacity

theorem ModPHammingCapacity.walshSign_bitCompl {n : Nat} (u x : Fin n → Bool) :
    walshSign u (bitComplVec x) = (if hamWeightVec u % 2 = 0 then (1 : Int) else -1) * walshSign u x := by sorry

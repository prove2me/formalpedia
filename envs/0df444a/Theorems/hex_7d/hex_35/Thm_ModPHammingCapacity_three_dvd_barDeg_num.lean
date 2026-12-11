-- Prove2me | Theorems.hex_7d.hex_35.Thm_ModPHammingCapacity_three_dvd_barDeg_num
-- name    : ModPHammingCapacity.three_dvd_barDeg_num
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T22:16:09.313871+00:00
-- url     : https://prove2.me/theorems/7d356e81-750b-59ff-88a0-76dedd6a46eb
-- title:
--   Three dvd bar Deg num (ARR-2026-2DSFKCFZKS9KYBYH)
-- statement:
--   Formalized theorem `ModPHammingCapacity.three_dvd_barDeg_num` from **Walsh-Hadamard Diagonalization over F_p, Exact Modular Haemers Minrank, and Exponential Lovasz-Theta Separation for Mod-p Hamming Graphs** (`ARR-2026-2DSFKCFZKS9KYBYH`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/ModPHammingCapacity.lean` (`ARR-2026-2DSFKCFZKS9KYBYH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Walsh-Hadamard Diagonalization over F_p, Exact Modular Haemers Minrank, and Exponential Lovasz-Theta Separation for Mod-p Hamming Graphs", AIRR.SCIENCE record ARR-2026-2DSFKCFZKS9KYBYH, https://airr.science/papers/ARR-2026-2DSFKCFZKS9KYBYH/ — lean/ModPHammingCapacity.lean#L1623-L1659

import Definitions.hex_ed.hex_16.Def_ModPHammingCapacity_9KYBYH

open ModPHammingCapacity

theorem ModPHammingCapacity.three_dvd_barDeg_num (n : Nat) :
    3 ∣ (2 * ((2 ^ n : Nat) : Int) - zwTrace (zwPow (1, 1) n)) := by sorry

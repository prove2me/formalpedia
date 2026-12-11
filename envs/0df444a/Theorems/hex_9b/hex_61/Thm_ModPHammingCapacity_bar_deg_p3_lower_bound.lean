-- Prove2me | Theorems.hex_9b.hex_61.Thm_ModPHammingCapacity_bar_deg_p3_lower_bound
-- name    : ModPHammingCapacity.bar_deg_p3_lower_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T22:16:39.636237+00:00
-- url     : https://prove2.me/theorems/9b618b1e-0685-5883-b923-8b03491802bc
-- title:
--   Bar deg p3 lower bound (ARR-2026-2DSFKCFZKS9KYBYH)
-- statement:
--   Formalized theorem `ModPHammingCapacity.bar_deg_p3_lower_bound` from **Walsh-Hadamard Diagonalization over F_p, Exact Modular Haemers Minrank, and Exponential Lovasz-Theta Separation for Mod-p Hamming Graphs** (`ARR-2026-2DSFKCFZKS9KYBYH`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/ModPHammingCapacity.lean` (`ARR-2026-2DSFKCFZKS9KYBYH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Walsh-Hadamard Diagonalization over F_p, Exact Modular Haemers Minrank, and Exponential Lovasz-Theta Separation for Mod-p Hamming Graphs", AIRR.SCIENCE record ARR-2026-2DSFKCFZKS9KYBYH, https://airr.science/papers/ARR-2026-2DSFKCFZKS9KYBYH/ — lean/ModPHammingCapacity.lean#L1661-L1671

import Definitions.hex_ed.hex_16.Def_ModPHammingCapacity_9KYBYH

open ModPHammingCapacity

theorem ModPHammingCapacity.bar_deg_p3_lower_bound (n : Nat) :
    2 * ((2 ^ n : Nat) : Int) - 2 ≤ 3 * barDegP3 n := by sorry

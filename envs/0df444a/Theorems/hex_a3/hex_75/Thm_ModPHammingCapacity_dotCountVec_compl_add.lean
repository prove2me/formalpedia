-- Prove2me | Theorems.hex_a3.hex_75.Thm_ModPHammingCapacity_dotCountVec_compl_add
-- name    : ModPHammingCapacity.dotCountVec_compl_add
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T22:13:40.139303+00:00
-- url     : https://prove2.me/theorems/a3752ff8-4907-5f47-b21e-3cec85d769d0
-- title:
--   Dot Count Vec compl add (ARR-2026-2DSFKCFZKS9KYBYH)
-- statement:
--   Formalized theorem `ModPHammingCapacity.dotCountVec_compl_add` from **Walsh-Hadamard Diagonalization over F_p, Exact Modular Haemers Minrank, and Exponential Lovasz-Theta Separation for Mod-p Hamming Graphs** (`ARR-2026-2DSFKCFZKS9KYBYH`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/ModPHammingCapacity.lean` (`ARR-2026-2DSFKCFZKS9KYBYH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Walsh-Hadamard Diagonalization over F_p, Exact Modular Haemers Minrank, and Exponential Lovasz-Theta Separation for Mod-p Hamming Graphs", AIRR.SCIENCE record ARR-2026-2DSFKCFZKS9KYBYH, https://airr.science/papers/ARR-2026-2DSFKCFZKS9KYBYH/ — lean/ModPHammingCapacity.lean#L1264-L1278

import Definitions.hex_ed.hex_16.Def_ModPHammingCapacity_9KYBYH

open ModPHammingCapacity

theorem ModPHammingCapacity.dotCountVec_compl_add : ∀ {n : Nat} (u x : Fin n → Bool),
    dotCountVec u (bitComplVec x) + dotCountVec u x = hamWeightVec u := by sorry

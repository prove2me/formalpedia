-- Prove2me | Theorems.hex_7b.hex_ee.Thm_ModPHammingCapacity_sumBoolVec_bitCompl
-- name    : ModPHammingCapacity.sumBoolVec_bitCompl
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T22:13:50.517627+00:00
-- url     : https://prove2.me/theorems/7bee31f0-fdec-5049-8851-996febbda65a
-- title:
--   Sum Bool Vec bit Compl (ARR-2026-2DSFKCFZKS9KYBYH)
-- statement:
--   Formalized theorem `ModPHammingCapacity.sumBoolVec_bitCompl` from **Walsh-Hadamard Diagonalization over F_p, Exact Modular Haemers Minrank, and Exponential Lovasz-Theta Separation for Mod-p Hamming Graphs** (`ARR-2026-2DSFKCFZKS9KYBYH`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/ModPHammingCapacity.lean` (`ARR-2026-2DSFKCFZKS9KYBYH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Walsh-Hadamard Diagonalization over F_p, Exact Modular Haemers Minrank, and Exponential Lovasz-Theta Separation for Mod-p Hamming Graphs", AIRR.SCIENCE record ARR-2026-2DSFKCFZKS9KYBYH, https://airr.science/papers/ARR-2026-2DSFKCFZKS9KYBYH/ — lean/ModPHammingCapacity.lean#L1296-L1320

import Definitions.hex_ed.hex_16.Def_ModPHammingCapacity_9KYBYH

open ModPHammingCapacity

theorem ModPHammingCapacity.sumBoolVec_bitCompl : ∀ {n : Nat} (f : (Fin n → Bool) → Int),
    sumBoolVec (fun x => f (bitComplVec x)) = sumBoolVec f := by sorry

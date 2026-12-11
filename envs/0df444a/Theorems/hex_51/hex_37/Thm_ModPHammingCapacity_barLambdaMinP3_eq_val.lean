-- Prove2me | Theorems.hex_51.hex_37.Thm_ModPHammingCapacity_barLambdaMinP3_eq_val
-- name    : ModPHammingCapacity.barLambdaMinP3_eq_val
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T22:15:50.876672+00:00
-- url     : https://prove2.me/theorems/5137b19f-8456-5d68-b38c-cf7d6bb8b0d1
-- title:
--   Bar Lambda Min P3 eq val (ARR-2026-2DSFKCFZKS9KYBYH)
-- statement:
--   Formalized theorem `ModPHammingCapacity.barLambdaMinP3_eq_val` from **Walsh-Hadamard Diagonalization over F_p, Exact Modular Haemers Minrank, and Exponential Lovasz-Theta Separation for Mod-p Hamming Graphs** (`ARR-2026-2DSFKCFZKS9KYBYH`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/ModPHammingCapacity.lean` (`ARR-2026-2DSFKCFZKS9KYBYH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Walsh-Hadamard Diagonalization over F_p, Exact Modular Haemers Minrank, and Exponential Lovasz-Theta Separation for Mod-p Hamming Graphs", AIRR.SCIENCE record ARR-2026-2DSFKCFZKS9KYBYH, https://airr.science/papers/ARR-2026-2DSFKCFZKS9KYBYH/ — lean/ModPHammingCapacity.lean#L1867-L1876

import Definitions.hex_ed.hex_16.Def_ModPHammingCapacity_9KYBYH

open ModPHammingCapacity

theorem ModPHammingCapacity.barLambdaMinP3_eq_val (n : Nat) (val : Int) (kstar : Nat)
    (hk1 : 1 ≤ kstar) (hkn : kstar ≤ n) (hval : barLambdaP3 n kstar = val)
    (hge : ∀ k : Nat, 1 ≤ k → k ≤ n → val ≤ barLambdaP3 n k) :
    barLambdaMinP3 n = val := by sorry

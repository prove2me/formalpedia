-- Prove2me | Theorems.hex_7a.hex_97.Thm_ModPHammingCapacity_bar_lambda_ge_of_sq_lt
-- name    : ModPHammingCapacity.bar_lambda_ge_of_sq_lt
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T22:16:31.784378+00:00
-- url     : https://prove2.me/theorems/7a972085-8def-50d1-80a2-3dc13cb2456e
-- title:
--   Bar lambda ge of sq lt (ARR-2026-2DSFKCFZKS9KYBYH)
-- statement:
--   Formalized theorem `ModPHammingCapacity.bar_lambda_ge_of_sq_lt` from **Walsh-Hadamard Diagonalization over F_p, Exact Modular Haemers Minrank, and Exponential Lovasz-Theta Separation for Mod-p Hamming Graphs** (`ARR-2026-2DSFKCFZKS9KYBYH`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/ModPHammingCapacity.lean` (`ARR-2026-2DSFKCFZKS9KYBYH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Walsh-Hadamard Diagonalization over F_p, Exact Modular Haemers Minrank, and Exponential Lovasz-Theta Separation for Mod-p Hamming Graphs", AIRR.SCIENCE record ARR-2026-2DSFKCFZKS9KYBYH, https://airr.science/papers/ARR-2026-2DSFKCFZKS9KYBYH/ — lean/ModPHammingCapacity.lean#L1878-L1917

import Definitions.hex_ed.hex_16.Def_ModPHammingCapacity_9KYBYH

open ModPHammingCapacity

theorem ModPHammingCapacity.bar_lambda_ge_of_sq_lt (n k : Nat) (M : Int) (hM : 0 ≤ M)
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (hlt : 4 * ((3 ^ k : Nat) : Int) ≤ 9 * (M * M)) :
    -M ≤ barLambdaP3 n k := by sorry

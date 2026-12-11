-- Prove2me | Theorems.hex_8a.hex_2c.Thm_ModPHammingCapacity_pow_even_mod_eq
-- name    : ModPHammingCapacity.pow_even_mod_eq
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T22:13:34.680961+00:00
-- url     : https://prove2.me/theorems/8a2c4908-5e36-5b04-be3e-cfbbba748eb9
-- title:
--   Pow even mod eq (ARR-2026-2DSFKCFZKS9KYBYH)
-- statement:
--   Formalized theorem `ModPHammingCapacity.pow_even_mod_eq` from **Walsh-Hadamard Diagonalization over F_p, Exact Modular Haemers Minrank, and Exponential Lovasz-Theta Separation for Mod-p Hamming Graphs** (`ARR-2026-2DSFKCFZKS9KYBYH`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/ModPHammingCapacity.lean` (`ARR-2026-2DSFKCFZKS9KYBYH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Walsh-Hadamard Diagonalization over F_p, Exact Modular Haemers Minrank, and Exponential Lovasz-Theta Separation for Mod-p Hamming Graphs", AIRR.SCIENCE record ARR-2026-2DSFKCFZKS9KYBYH, https://airr.science/papers/ARR-2026-2DSFKCFZKS9KYBYH/ — lean/ModPHammingCapacity.lean#L1241-L1248

import Definitions.hex_ed.hex_16.Def_ModPHammingCapacity_9KYBYH

open ModPHammingCapacity

theorem ModPHammingCapacity.pow_even_mod_eq (p a b : Nat) (hsq : (a * a) % p = (b * b) % p) :
    ∀ k : Nat, (a ^ (2 * k)) % p = (b ^ (2 * k)) % p := by sorry

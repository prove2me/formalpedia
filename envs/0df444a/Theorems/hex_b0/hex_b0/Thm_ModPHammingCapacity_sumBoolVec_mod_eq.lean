-- Prove2me | Theorems.hex_b0.hex_b0.Thm_ModPHammingCapacity_sumBoolVec_mod_eq
-- name    : ModPHammingCapacity.sumBoolVec_mod_eq
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T22:13:57.656042+00:00
-- url     : https://prove2.me/theorems/b0b05e30-5661-5835-8b99-808c81b8565d
-- title:
--   Sum Bool Vec mod eq (ARR-2026-2DSFKCFZKS9KYBYH)
-- statement:
--   Formalized theorem `ModPHammingCapacity.sumBoolVec_mod_eq` from **Walsh-Hadamard Diagonalization over F_p, Exact Modular Haemers Minrank, and Exponential Lovasz-Theta Separation for Mod-p Hamming Graphs** (`ARR-2026-2DSFKCFZKS9KYBYH`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/ModPHammingCapacity.lean` (`ARR-2026-2DSFKCFZKS9KYBYH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Walsh-Hadamard Diagonalization over F_p, Exact Modular Haemers Minrank, and Exponential Lovasz-Theta Separation for Mod-p Hamming Graphs", AIRR.SCIENCE record ARR-2026-2DSFKCFZKS9KYBYH, https://airr.science/papers/ARR-2026-2DSFKCFZKS9KYBYH/ — lean/ModPHammingCapacity.lean#L1322-L1329

import Definitions.hex_ed.hex_16.Def_ModPHammingCapacity_9KYBYH

open ModPHammingCapacity

theorem ModPHammingCapacity.sumBoolVec_mod_eq {p : Nat} : ∀ {n : Nat} (f g : (Fin n → Bool) → Int),
    (∀ x, f x % (p : Int) = g x % (p : Int)) →
    sumBoolVec f % (p : Int) = sumBoolVec g % (p : Int) := by sorry

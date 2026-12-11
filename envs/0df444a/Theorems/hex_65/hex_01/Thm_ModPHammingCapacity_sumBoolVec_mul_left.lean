-- Prove2me | Theorems.hex_65.hex_01.Thm_ModPHammingCapacity_sumBoolVec_mul_left
-- name    : ModPHammingCapacity.sumBoolVec_mul_left
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T22:13:17.198667+00:00
-- url     : https://prove2.me/theorems/65014b8f-853f-5866-93f6-8a819896adaa
-- title:
--   Sum Bool Vec mul left (ARR-2026-2DSFKCFZKS9KYBYH)
-- statement:
--   Formalized theorem `ModPHammingCapacity.sumBoolVec_mul_left` from **Walsh-Hadamard Diagonalization over F_p, Exact Modular Haemers Minrank, and Exponential Lovasz-Theta Separation for Mod-p Hamming Graphs** (`ARR-2026-2DSFKCFZKS9KYBYH`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/ModPHammingCapacity.lean` (`ARR-2026-2DSFKCFZKS9KYBYH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Walsh-Hadamard Diagonalization over F_p, Exact Modular Haemers Minrank, and Exponential Lovasz-Theta Separation for Mod-p Hamming Graphs", AIRR.SCIENCE record ARR-2026-2DSFKCFZKS9KYBYH, https://airr.science/papers/ARR-2026-2DSFKCFZKS9KYBYH/ — lean/ModPHammingCapacity.lean#L1168-L1173

import Definitions.hex_ed.hex_16.Def_ModPHammingCapacity_9KYBYH

open ModPHammingCapacity

theorem ModPHammingCapacity.sumBoolVec_mul_left : ∀ {n : Nat} (c : Int) (f : (Fin n → Bool) → Int),
    sumBoolVec (fun x => c * f x) = c * sumBoolVec f := by sorry

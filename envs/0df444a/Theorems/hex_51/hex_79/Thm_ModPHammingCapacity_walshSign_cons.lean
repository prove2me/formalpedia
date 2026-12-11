-- Prove2me | Theorems.hex_51.hex_79.Thm_ModPHammingCapacity_walshSign_cons
-- name    : ModPHammingCapacity.walshSign_cons
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T22:13:08.234538+00:00
-- url     : https://prove2.me/theorems/5179a261-159f-56c5-91ed-1f6d6c90fdde
-- title:
--   Walsh Sign cons
-- statement:
--   ============================================================================ Section 4: Explicit Walsh-Hadamard Orthogonality & Antipodal Vanishing ============================================================================
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ModPHammingCapacity.walshSign_cons` from `lean/ModPHammingCapacity.lean` (`ARR-2026-2DSFKCFZKS9KYBYH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Walsh-Hadamard Diagonalization over F_p, Exact Modular Haemers Minrank, and Exponential Lovasz-Theta Separation for Mod-p Hamming Graphs", AIRR.SCIENCE record ARR-2026-2DSFKCFZKS9KYBYH, https://airr.science/papers/ARR-2026-2DSFKCFZKS9KYBYH/ — lean/ModPHammingCapacity.lean#L1147-L1166

import Definitions.hex_ed.hex_16.Def_ModPHammingCapacity_9KYBYH

open ModPHammingCapacity

theorem ModPHammingCapacity.walshSign_cons {n : Nat} (u : Fin (n + 1) → Bool) (b : Bool) (tail : Fin n → Bool) :
    walshSign u (finCons b tail) =
    (if u ⟨0, Nat.zero_lt_succ n⟩ && b then (-1 : Int) else 1) *
    walshSign (fun i => u i.succ) tail := by sorry

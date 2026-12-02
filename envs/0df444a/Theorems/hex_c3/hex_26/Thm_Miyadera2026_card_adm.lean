-- Prove2me | Theorems.hex_c3.hex_26.Thm_Miyadera2026_card_adm
-- name    : Miyadera2026.card_adm
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T15:17:00.97188+00:00
-- url     : https://prove2.me/theorems/c326685f-47e3-5998-ba2f-2160c1dd1e7a
-- title:
--   Lemma 2.2: number of admissible keys
-- statement:
--   For $n\ge1$, the number of answer keys of length $n$ with no three equal consecutive answers is $|A_n|=2F_{n+1}$.
-- source:
--   R. Miyadera, A habit of a teacher: an exact formula for a weighted version and a computer-assisted proof of the original puzzle, arXiv:2612.00079v1 (2026), Lemma 2.2

import Definitions.hex_12.hex_50.Def_Miyadera2026_Defs
import Mathlib

namespace Miyadera2026
open Finset Matrix

theorem card_adm (n : ℕ) (hn : 1 ≤ n) : (adm n).card = 2 * Nat.fib (n + 1) := by sorry

end Miyadera2026

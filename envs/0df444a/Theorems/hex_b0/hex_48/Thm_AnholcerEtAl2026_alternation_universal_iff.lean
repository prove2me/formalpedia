-- Prove2me | Theorems.hex_b0.hex_48.Thm_AnholcerEtAl2026_alternation_universal_iff
-- name    : AnholcerEtAl2026.alternation_universal_iff
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T13:26:34.830947+00:00
-- url     : https://prove2.me/theorems/b04881d0-e3f4-5ec0-afa1-fa5a557e8dec
-- title:
--   Remark 3.3: plain alternation
-- statement:
--   The prefix of length $m$ of $ABAB\cdots$ is universal iff $m\in\{0,1,2,4\}$.
-- source:
--   M. Anholcer, M. Bartkowiak, B. Bosek, J. Grytczuk, How long can a draft be fair? Picking orders that guarantee EFX for every Borda profile, arXiv:2611.41596v1 (2026), Remark 3.3

import Definitions.hex_77.hex_8f.Def_AnholcerEtAl2026_Defs
import Mathlib

namespace AnholcerEtAl2026
open Finset

theorem alternation_universal_iff (m : ℕ) :
    Universal ⊤ (((List.replicate m ([0, 1] : List (Fin 2))).flatten).take m) ↔
      m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 4 := by sorry

end AnholcerEtAl2026

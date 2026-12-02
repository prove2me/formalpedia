-- Prove2me | Theorems.hex_ae.hex_fc.Thm_AnholcerEtAl2026_roundRobin_universal_iff
-- name    : AnholcerEtAl2026.roundRobin_universal_iff
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T13:29:17.259406+00:00
-- url     : https://prove2.me/theorems/aefcae88-3575-5cd3-a0c9-6e732009ea26
-- title:
--   Proposition 7.3: round robin
-- statement:
--   For $n\ge2$, the round-robin word $1\,2\cdots n\,1\,2\cdots$ of length $m$ is universal for $K_n$ iff $m\le n$ or $(n,m)=(2,4)$.
-- source:
--   M. Anholcer, M. Bartkowiak, B. Bosek, J. Grytczuk, How long can a draft be fair? Picking orders that guarantee EFX for every Borda profile, arXiv:2611.41596v1 (2026), Proposition 7.3

import Definitions.hex_77.hex_8f.Def_AnholcerEtAl2026_Defs
import Mathlib

namespace AnholcerEtAl2026
open Finset

theorem roundRobin_universal_iff (n m : ℕ) (hn : 2 ≤ n) :
    Universal ⊤ (roundRobin n m (by omega)) ↔ m ≤ n ∨ (n = 2 ∧ m = 4) := by sorry

end AnholcerEtAl2026

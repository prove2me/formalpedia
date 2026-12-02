-- Prove2me | Theorems.hex_6d.hex_ed.Thm_AnholcerEtAl2026_universal_iff_exact
-- name    : AnholcerEtAl2026.universal_iff_exact
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T13:25:31.392006+00:00
-- url     : https://prove2.me/theorems/6dedfb70-b4b1-5a9c-b8c6-6c0464f66094
-- title:
--   Theorem 2.7: universality criterion
-- statement:
--   $w$ is universal for $G$ iff for every arc $i\to j$ of $G$ with $X_j$ nonempty, $F_j-F_i+\Lambda^1_{ij}\le c(d_j)$, where $d_j$ is the last turn of $j$.
-- source:
--   M. Anholcer, M. Bartkowiak, B. Bosek, J. Grytczuk, How long can a draft be fair? Picking orders that guarantee EFX for every Borda profile, arXiv:2611.41596v1 (2026), Theorem 2.7

import Definitions.hex_77.hex_8f.Def_AnholcerEtAl2026_Defs
import Mathlib

namespace AnholcerEtAl2026
open Finset

theorem universal_iff_exact {n : ℕ} (G : SimpleGraph (Fin n)) (w : List (Fin n)) :
    Universal G w ↔ ∀ i j, G.Adj i j → ∀ hX : (turnsOf w j).Nonempty,
      (F w j : ℤ) - F w i + Lam w 1 i j ≤ cval w ((turnsOf w j).max' hX) := by sorry

end AnholcerEtAl2026

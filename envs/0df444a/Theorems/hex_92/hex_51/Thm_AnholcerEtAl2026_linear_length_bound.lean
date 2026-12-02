-- Prove2me | Theorems.hex_92.hex_51.Thm_AnholcerEtAl2026_linear_length_bound
-- name    : AnholcerEtAl2026.linear_length_bound
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T13:33:34.744192+00:00
-- url     : https://prove2.me/theorems/92513423-24db-5f04-bc52-4de8f170c476
-- title:
--   Theorem 5.4: a linear length bound
-- statement:
--   If $n>0$ and every component of $G$ has at least three vertices, every universal word has fewer than $17n+153\,\alpha(G)$ items, and $17n+153\,\alpha(G)\le170n-153$.
-- source:
--   M. Anholcer, M. Bartkowiak, B. Bosek, J. Grytczuk, How long can a draft be fair? Picking orders that guarantee EFX for every Borda profile, arXiv:2611.41596v1 (2026), Theorem 5.4

import Definitions.hex_77.hex_8f.Def_AnholcerEtAl2026_Defs
import Mathlib

namespace AnholcerEtAl2026
open Finset

theorem linear_length_bound {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n))
    (hG : ∀ v, 3 ≤ (G.connectedComponentMk v).supp.ncard) (w : List (Fin n))
    (hw : Universal G w) :
    w.length < 17 * n + 153 * G.indepNum ∧ 17 * n + 153 * G.indepNum ≤ 170 * n - 153 := by sorry

end AnholcerEtAl2026

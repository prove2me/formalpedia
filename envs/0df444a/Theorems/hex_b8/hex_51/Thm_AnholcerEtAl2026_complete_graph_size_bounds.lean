-- Prove2me | Theorems.hex_b8.hex_51.Thm_AnholcerEtAl2026_complete_graph_size_bounds
-- name    : AnholcerEtAl2026.complete_graph_size_bounds
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T13:28:38.291262+00:00
-- url     : https://prove2.me/theorems/b851de6b-b9f9-51ce-85c9-b3ecc4566b9d
-- title:
--   Corollary 6.6: size bounds for complete graphs
-- statement:
--   For $n\ge3$ and a universal word for $K_n$ of length $m>n$: if $n\ge6$ every agent picks at most $3$ times and $m\le3n$; $m\le17$ for $n=5$; $m\le15$ for $n=4$; $m\le21$ for $n=3$.
-- source:
--   M. Anholcer, M. Bartkowiak, B. Bosek, J. Grytczuk, How long can a draft be fair? Picking orders that guarantee EFX for every Borda profile, arXiv:2611.41596v1 (2026), Corollary 6.6

import Definitions.hex_77.hex_8f.Def_AnholcerEtAl2026_Defs
import Mathlib

namespace AnholcerEtAl2026
open Finset

theorem complete_graph_size_bounds {n : ℕ} (hn : 3 ≤ n) (w : List (Fin n)) (hw : Universal ⊤ w)
    (hm : n < w.length) :
    (6 ≤ n → (∀ a, w.count a ≤ 3) ∧ w.length ≤ 3 * n) ∧
    (n = 5 → w.length ≤ 17) ∧ (n = 4 → w.length ≤ 15) ∧ (n = 3 → w.length ≤ 21) := by sorry

end AnholcerEtAl2026

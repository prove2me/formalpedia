-- Prove2me | Theorems.hex_c6.hex_c4.Thm_AnholcerEtAl2026_count_spread
-- name    : AnholcerEtAl2026.count_spread
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T13:28:15.254649+00:00
-- url     : https://prove2.me/theorems/c6c41643-720f-5592-9597-ac1c32b990c4
-- title:
--   Lemma 6.4: count spread
-- statement:
--   For $n\ge3$ and a universal word for $K_n$ in which every agent picks, with $a$ an agent of least count: every agent $b$ picks at most $b_a+\lfloor (b_a+n-3)/(n-2)\rfloor$ times.
-- source:
--   M. Anholcer, M. Bartkowiak, B. Bosek, J. Grytczuk, How long can a draft be fair? Picking orders that guarantee EFX for every Borda profile, arXiv:2611.41596v1 (2026), Lemma 6.4

import Definitions.hex_77.hex_8f.Def_AnholcerEtAl2026_Defs
import Mathlib

namespace AnholcerEtAl2026
open Finset

theorem count_spread {n : ℕ} (hn : 3 ≤ n) (w : List (Fin n)) (hw : Universal ⊤ w)
    (hne : ∀ a, 0 < w.count a) (a b : Fin n) (ha : ∀ x, w.count a ≤ w.count x) :
    w.count b ≤ w.count a + (w.count a + n - 3) / (n - 2) := by sorry

end AnholcerEtAl2026

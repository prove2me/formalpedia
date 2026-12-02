-- Prove2me | Theorems.hex_83.hex_63.Thm_AnholcerEtAl2026_prefix_interlacing
-- name    : AnholcerEtAl2026.prefix_interlacing
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T13:27:37.865887+00:00
-- url     : https://prove2.me/theorems/8363028b-e7d4-5f41-89f6-218caa31a8a2
-- title:
--   Theorem 4.5: prefix interlacing
-- statement:
--   Under arbitrary nonnegative additive values and every sincere tie-breaking, $w$ is universal for $G$ iff it is interlaced for $G$; if $G$ has no isolated vertex, a universal word of length $m$ exists iff $m\le n+\alpha(G)$.
-- source:
--   M. Anholcer, M. Bartkowiak, B. Bosek, J. Grytczuk, How long can a draft be fair? Picking orders that guarantee EFX for every Borda profile, arXiv:2611.41596v1 (2026), Theorem 4.5

import Definitions.hex_77.hex_8f.Def_AnholcerEtAl2026_Defs
import Mathlib

namespace AnholcerEtAl2026
open Finset

theorem prefix_interlacing {n : ℕ} (G : SimpleGraph (Fin n)) :
    (∀ w : List (Fin n), UniversalAdditive G w ↔ Interlaced G w) ∧
    ((∀ v, ∃ u, G.Adj v u) → ∀ m, (∃ w : List (Fin n), w.length = m ∧ UniversalAdditive G w) ↔
      m ≤ n + G.indepNum) := by sorry

end AnholcerEtAl2026

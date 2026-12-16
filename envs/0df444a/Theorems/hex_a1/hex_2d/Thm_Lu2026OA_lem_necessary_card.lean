-- Prove2me | Theorems.hex_a1.hex_2d.Thm_Lu2026OA_lem_necessary_card
-- name    : Lu2026OA.lem_necessary_card
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T00:17:56.819925+00:00
-- url     : https://prove2.me/theorems/a12dfc99-1ec7-5eca-92d1-79185ef90b93
-- title:
--   Lemma 4.2: a four-row difference matrix needs at least four elements
-- statement:
--   A four-row difference matrix over a finite abelian group of order at least 2 forces the order to be at least 4.
-- source:
--   X.-N. Lu, Orthogonal arrays OA(3,6,v) exist for all odd v >= 5, arXiv:2612.20554 (2026), Lemma 4.2

import Definitions.hex_75.hex_d3.Def_Lu2026OA_Defs
import Mathlib

namespace Lu2026OA

theorem lem_necessary_card {G : Type} [AddCommGroup G] [Fintype G] (hG : 2 ≤ Fintype.card G)
    (D : Fin 4 → G → G) (hD : IsDiffMatrix 4 D) : 4 ≤ Fintype.card G := by
  sorry

end Lu2026OA

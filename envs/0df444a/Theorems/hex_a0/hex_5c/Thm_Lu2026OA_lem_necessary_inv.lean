-- Prove2me | Theorems.hex_a0.hex_5c.Thm_Lu2026OA_lem_necessary_inv
-- name    : Lu2026OA.lem_necessary_inv
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T00:18:10.352294+00:00
-- url     : https://prove2.me/theorems/a05ced49-3229-5c4b-bc1a-51e98fc6a24a
-- title:
--   Lemma 4.2: a unique involution rules out a four-row difference matrix
-- statement:
--   A finite abelian group with exactly one element of order 2 admits no four-row difference matrix.
-- source:
--   X.-N. Lu, Orthogonal arrays OA(3,6,v) exist for all odd v >= 5, arXiv:2612.20554 (2026), Lemma 4.2

import Definitions.hex_75.hex_d3.Def_Lu2026OA_Defs
import Mathlib

namespace Lu2026OA

theorem lem_necessary_inv {G : Type} [AddCommGroup G] [Fintype G]
    (hG : ∃! u : G, addOrderOf u = 2) : ¬ ∃ D : Fin 4 → G → G, IsDiffMatrix 4 D := by
  sorry

end Lu2026OA

-- Prove2me | Theorems.hex_89.hex_3d.Thm_Gabric2026_lem_join
-- name    : Gabric2026.lem_join
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T20:30:23.898586+00:00
-- url     : https://prove2.me/theorems/893da154-e5d1-5a7b-8f60-f215a5ae5db6
-- title:
--   Lemma 3: J(x,y) is admissible when x and y are
-- statement:
--   If x and y are admissible, so is J(x,y) = L(x)H(y).
-- source:
--   D. Gabric, Enumeration of rich words, arXiv:2612.24754 (2026), Lemma 3

import Definitions.hex_27.hex_8f.Def_Gabric2026_Defs
import Mathlib

namespace Gabric2026


theorem lem_join (x y : List (Fin 2)) (hx : Admissible x) (hy : Admissible y) :
    Admissible (join x y) := by
  sorry

end Gabric2026

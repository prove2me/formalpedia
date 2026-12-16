-- Prove2me | Theorems.hex_d4.hex_15.Thm_Liu2026_kraus_span
-- name    : Liu2026.kraus_span
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T22:30:25.377357+00:00
-- url     : https://prove2.me/theorems/d4153425-13b0-59d4-9221-01aca96d84a2
-- title:
--   Two-Kraus example: the four products E_b^H E_c span D_4
-- statement:
--   The complex span of E_b^H E_c for b, c in {0,1} is the whole diagonal algebra of M_4.
-- source:
--   B. Liu, Rank-two scalar compressions and the dimension threshold for a correctable qubit, arXiv:2612.14414 (2026), Two-noise-operator example

import Definitions.hex_54.hex_9b.Def_Liu2026_Defs
import Mathlib

namespace Liu2026

open Matrix

theorem kraus_span :
    Submodule.span ℂ (Set.range (fun bc : Fin 2 × Fin 2 => (Ekr bc.1)ᴴ * Ekr bc.2)) =
      diagAlg 4 := by
  sorry

end Liu2026

-- Prove2me | Theorems.hex_99.hex_d1.Thm_Liu2026_kraus_normalized
-- name    : Liu2026.kraus_normalized
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T22:29:42.936485+00:00
-- url     : https://prove2.me/theorems/99d14d1e-2f03-5cee-99ab-417722f6164f
-- title:
--   Two-Kraus example: E_0^H E_0 + E_1^H E_1 = I
-- statement:
--   The two diagonal Kraus operators with entries <b|v_a> of the four-level example form a channel.
-- source:
--   B. Liu, Rank-two scalar compressions and the dimension threshold for a correctable qubit, arXiv:2612.14414 (2026), Two-noise-operator example

import Definitions.hex_54.hex_9b.Def_Liu2026_Defs
import Mathlib

namespace Liu2026

open Matrix

theorem kraus_normalized : ∑ b, (Ekr b)ᴴ * Ekr b = 1 := by
  sorry

end Liu2026

-- Prove2me | Theorems.hex_5b.hex_b9.Thm_Liu2026_hq_eq_span
-- name    : Liu2026.hq_eq_span
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T21:04:55.391453+00:00
-- url     : https://prove2.me/theorems/5bb9a3ea-022b-5752-ad11-f00bd1cdb428
-- title:
--   Lemma 4(a): H is the real span of {I, i sigma1, i sigma2, i sigma3}
-- statement:
--   The matrices [[alpha, beta], [-conj beta, conj alpha]] are exactly the real linear combinations of I, i sigma1, i sigma2, i sigma3.
-- source:
--   B. Liu, Rank-two scalar compressions and the dimension threshold for a correctable qubit, arXiv:2612.14414 (2026), Lemma 4(a)

import Definitions.hex_54.hex_9b.Def_Liu2026_Defs
import Mathlib

namespace Liu2026

open Matrix

theorem hq_eq_span :
    Hq = {h | ∃ c : Fin 4 → ℝ, h = ∑ i, (c i : ℂ) • U4 i} := by
  sorry

end Liu2026

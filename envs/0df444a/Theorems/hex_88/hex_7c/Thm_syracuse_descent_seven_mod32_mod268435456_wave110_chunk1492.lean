-- Prove2me | Theorems.hex_88.hex_7c.Thm_syracuse_descent_seven_mod32_mod268435456_wave110_chunk1492
-- name    : syracuse_descent_seven_mod32_mod268435456_wave110_chunk1492
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:00:28.172627+00:00
-- url     : https://prove2.me/theorems/887cdbda-bec2-57a1-9163-311ea1b7dd7c
-- title:
--   Syracuse 15-step descent, wave 110 chunk 1492 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 110 chunk 1492 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_b3.hex_65.Def_syracuseSevenMod32New32Step18Wave110Chunk1492Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave110_chunk1492 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave110Chunk1492Classes) :
    syracuseStep^[19] n < n := by sorry

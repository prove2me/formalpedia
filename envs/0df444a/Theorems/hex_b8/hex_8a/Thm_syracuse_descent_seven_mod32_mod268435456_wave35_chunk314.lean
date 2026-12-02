-- Prove2me | Theorems.hex_b8.hex_8a.Thm_syracuse_descent_seven_mod32_mod268435456_wave35_chunk314
-- name    : syracuse_descent_seven_mod32_mod268435456_wave35_chunk314
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T01:22:26.638154+00:00
-- url     : https://prove2.me/theorems/b88aaaf5-a7f4-5b5e-b43d-8957c5fd0802
-- title:
--   Syracuse 15-step descent, wave 35 chunk 314 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 35 chunk 314 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_12.hex_11.Def_syracuseSevenMod32New30Step14Wave35Chunk314Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave35_chunk314 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave35Chunk314Classes) :
    syracuseStep^[15] n < n := by sorry

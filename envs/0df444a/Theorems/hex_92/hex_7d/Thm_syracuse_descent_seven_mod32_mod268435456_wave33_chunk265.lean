-- Prove2me | Theorems.hex_92.hex_7d.Thm_syracuse_descent_seven_mod32_mod268435456_wave33_chunk265
-- name    : syracuse_descent_seven_mod32_mod268435456_wave33_chunk265
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T00:59:51.759343+00:00
-- url     : https://prove2.me/theorems/927d8278-0a15-5e12-be22-4388b9f98347
-- title:
--   Syracuse 15-step descent, wave 33 chunk 265 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 33 chunk 265 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_41.hex_59.Def_syracuseSevenMod32New30Step14Wave33Chunk265Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave33_chunk265 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave33Chunk265Classes) :
    syracuseStep^[15] n < n := by sorry

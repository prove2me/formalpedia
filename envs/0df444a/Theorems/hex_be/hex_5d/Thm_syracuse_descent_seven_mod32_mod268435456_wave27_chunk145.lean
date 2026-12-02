-- Prove2me | Theorems.hex_be.hex_5d.Thm_syracuse_descent_seven_mod32_mod268435456_wave27_chunk145
-- name    : syracuse_descent_seven_mod32_mod268435456_wave27_chunk145
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T23:56:36.323598+00:00
-- url     : https://prove2.me/theorems/be5d7ca8-6d7c-5363-8352-d3cef3f32ce8
-- title:
--   Syracuse 15-step descent, wave 27 chunk 145 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 27 chunk 145 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_15.hex_9d.Def_syracuseSevenMod32New30Step14Wave27Chunk145Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave27_chunk145 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave27Chunk145Classes) :
    syracuseStep^[15] n < n := by sorry

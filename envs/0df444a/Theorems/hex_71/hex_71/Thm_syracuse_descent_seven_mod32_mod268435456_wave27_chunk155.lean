-- Prove2me | Theorems.hex_71.hex_71.Thm_syracuse_descent_seven_mod32_mod268435456_wave27_chunk155
-- name    : syracuse_descent_seven_mod32_mod268435456_wave27_chunk155
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T23:56:36.30327+00:00
-- url     : https://prove2.me/theorems/7171d69b-cf7f-543f-b282-d49bf0ad8fef
-- title:
--   Syracuse 15-step descent, wave 27 chunk 155 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 27 chunk 155 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_a5.hex_58.Def_syracuseSevenMod32New30Step14Wave27Chunk155Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave27_chunk155 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave27Chunk155Classes) :
    syracuseStep^[15] n < n := by sorry

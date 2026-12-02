-- Prove2me | Theorems.hex_b3.hex_c8.Thm_syracuse_descent_seven_mod32_mod268435456_wave22_chunk48
-- name    : syracuse_descent_seven_mod32_mod268435456_wave22_chunk48
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T23:06:55.073576+00:00
-- url     : https://prove2.me/theorems/b3c85b18-cc1b-52da-8b70-d60c0b4d0093
-- title:
--   Syracuse 15-step descent, wave 22 chunk 48 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 22 chunk 48 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_9f.hex_07.Def_syracuseSevenMod32New30Step14Wave22Chunk48Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave22_chunk48 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave22Chunk48Classes) :
    syracuseStep^[15] n < n := by sorry

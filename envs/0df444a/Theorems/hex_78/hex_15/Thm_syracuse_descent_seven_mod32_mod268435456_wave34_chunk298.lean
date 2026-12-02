-- Prove2me | Theorems.hex_78.hex_15.Thm_syracuse_descent_seven_mod32_mod268435456_wave34_chunk298
-- name    : syracuse_descent_seven_mod32_mod268435456_wave34_chunk298
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T01:11:03.637162+00:00
-- url     : https://prove2.me/theorems/78153155-b1ac-54ee-a05b-5ef91597cb0c
-- title:
--   Syracuse 15-step descent, wave 34 chunk 298 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 34 chunk 298 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_11.hex_9c.Def_syracuseSevenMod32New30Step14Wave34Chunk298Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave34_chunk298 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave34Chunk298Classes) :
    syracuseStep^[15] n < n := by sorry

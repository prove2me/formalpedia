-- Prove2me | Theorems.hex_70.hex_51.Thm_syracuse_descent_seven_mod32_mod268435456_wave32_chunk248
-- name    : syracuse_descent_seven_mod32_mod268435456_wave32_chunk248
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T00:48:55.048448+00:00
-- url     : https://prove2.me/theorems/7051da1c-4077-55f8-b98d-5c19f0292e07
-- title:
--   Syracuse 15-step descent, wave 32 chunk 248 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 32 chunk 248 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_f0.hex_b7.Def_syracuseSevenMod32New30Step14Wave32Chunk248Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave32_chunk248 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave32Chunk248Classes) :
    syracuseStep^[15] n < n := by sorry

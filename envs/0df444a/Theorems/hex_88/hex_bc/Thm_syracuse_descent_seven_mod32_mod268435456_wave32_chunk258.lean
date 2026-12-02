-- Prove2me | Theorems.hex_88.hex_bc.Thm_syracuse_descent_seven_mod32_mod268435456_wave32_chunk258
-- name    : syracuse_descent_seven_mod32_mod268435456_wave32_chunk258
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T00:48:57.158175+00:00
-- url     : https://prove2.me/theorems/88bc460a-da2c-5a3f-9d02-5ec489b9fbb1
-- title:
--   Syracuse 15-step descent, wave 32 chunk 258 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 32 chunk 258 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_71.hex_b0.Def_syracuseSevenMod32New30Step14Wave32Chunk258Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave32_chunk258 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave32Chunk258Classes) :
    syracuseStep^[15] n < n := by sorry

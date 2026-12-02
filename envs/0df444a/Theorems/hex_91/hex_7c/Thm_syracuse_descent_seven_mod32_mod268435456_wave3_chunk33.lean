-- Prove2me | Theorems.hex_91.hex_7c.Thm_syracuse_descent_seven_mod32_mod268435456_wave3_chunk33
-- name    : syracuse_descent_seven_mod32_mod268435456_wave3_chunk33
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T18:59:42.386506+00:00
-- url     : https://prove2.me/theorems/917c98bc-2804-5bf5-ae26-915ac6d07a72
-- title:
--   Syracuse 15-step descent, wave 3 chunk 33 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 3 chunk 33 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_fa.hex_e3.Def_syracuseSevenMod32New28Step14Wave3Chunk33Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave3_chunk33 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave3Chunk33Classes) :
    syracuseStep^[15] n < n := by sorry

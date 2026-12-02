-- Prove2me | Theorems.hex_95.hex_cc.Thm_syracuse_descent_seven_mod32_mod268435456_wave5_chunk66
-- name    : syracuse_descent_seven_mod32_mod268435456_wave5_chunk66
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T19:22:08.719609+00:00
-- url     : https://prove2.me/theorems/95ccc056-a384-51d2-a693-3b3af83465d8
-- title:
--   Syracuse 15-step descent, wave 5 chunk 66 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 5 chunk 66 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_98.hex_21.Def_syracuseSevenMod32New28Step14Wave5Chunk66Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave5_chunk66 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave5Chunk66Classes) :
    syracuseStep^[15] n < n := by sorry

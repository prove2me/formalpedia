-- Prove2me | Theorems.hex_5e.hex_cf.Thm_syracuse_descent_seven_mod32_mod268435456_wave18_chunk166
-- name    : syracuse_descent_seven_mod32_mod268435456_wave18_chunk166
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T22:19:09.94093+00:00
-- url     : https://prove2.me/theorems/5ecf1718-ea23-5bd0-806b-39a262cde221
-- title:
--   Syracuse 15-step descent, wave 18 chunk 166 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 18 chunk 166 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_49.hex_d0.Def_syracuseSevenMod32New28Step16Wave18Chunk166Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave18_chunk166 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave18Chunk166Classes) :
    syracuseStep^[17] n < n := by sorry

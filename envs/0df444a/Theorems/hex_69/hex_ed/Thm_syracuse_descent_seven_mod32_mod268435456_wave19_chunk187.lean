-- Prove2me | Theorems.hex_69.hex_ed.Thm_syracuse_descent_seven_mod32_mod268435456_wave19_chunk187
-- name    : syracuse_descent_seven_mod32_mod268435456_wave19_chunk187
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T22:31:50.021523+00:00
-- url     : https://prove2.me/theorems/69ed7dfc-35b0-50f9-9c8f-04c5f6080774
-- title:
--   Syracuse 15-step descent, wave 19 chunk 187 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 19 chunk 187 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_65.hex_89.Def_syracuseSevenMod32New28Step16Wave19Chunk187Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave19_chunk187 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave19Chunk187Classes) :
    syracuseStep^[17] n < n := by sorry

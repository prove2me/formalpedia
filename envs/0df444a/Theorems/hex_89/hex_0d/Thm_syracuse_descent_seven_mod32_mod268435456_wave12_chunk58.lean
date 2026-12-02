-- Prove2me | Theorems.hex_89.hex_0d.Thm_syracuse_descent_seven_mod32_mod268435456_wave12_chunk58
-- name    : syracuse_descent_seven_mod32_mod268435456_wave12_chunk58
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T21:12:49.839243+00:00
-- url     : https://prove2.me/theorems/890da3ce-88e2-599d-975f-02f333c9a2f6
-- title:
--   Syracuse 15-step descent, wave 12 chunk 58 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 12 chunk 58 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_64.hex_89.Def_syracuseSevenMod32New28Step16Wave12Chunk58Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave12_chunk58 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave12Chunk58Classes) :
    syracuseStep^[17] n < n := by sorry

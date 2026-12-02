-- Prove2me | Theorems.hex_84.hex_6b.Thm_syracuse_descent_seven_mod32_mod268435456_wave12_chunk49
-- name    : syracuse_descent_seven_mod32_mod268435456_wave12_chunk49
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T21:12:50.251953+00:00
-- url     : https://prove2.me/theorems/846b9c59-db31-5c32-b2b2-f98d9aebad7d
-- title:
--   Syracuse 15-step descent, wave 12 chunk 49 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 12 chunk 49 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_67.hex_d8.Def_syracuseSevenMod32New28Step16Wave12Chunk49Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave12_chunk49 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave12Chunk49Classes) :
    syracuseStep^[17] n < n := by sorry

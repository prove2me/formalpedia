-- Prove2me | Theorems.hex_9a.hex_74.Thm_syracuse_descent_seven_mod32_mod268435456_wave12_chunk42
-- name    : syracuse_descent_seven_mod32_mod268435456_wave12_chunk42
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T21:12:49.231057+00:00
-- url     : https://prove2.me/theorems/9a742f37-d321-5925-8646-20f4e1e6bc47
-- title:
--   Syracuse 15-step descent, wave 12 chunk 42 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 12 chunk 42 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_ab.hex_7a.Def_syracuseSevenMod32New28Step16Wave12Chunk42Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave12_chunk42 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave12Chunk42Classes) :
    syracuseStep^[17] n < n := by sorry

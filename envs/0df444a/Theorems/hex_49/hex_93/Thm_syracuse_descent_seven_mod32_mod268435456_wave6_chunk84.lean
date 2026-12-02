-- Prove2me | Theorems.hex_49.hex_93.Thm_syracuse_descent_seven_mod32_mod268435456_wave6_chunk84
-- name    : syracuse_descent_seven_mod32_mod268435456_wave6_chunk84
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T19:33:16.15537+00:00
-- url     : https://prove2.me/theorems/4993cba6-f401-5a9e-8276-e9475600eb0b
-- title:
--   Syracuse 15-step descent, wave 6 chunk 84 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 6 chunk 84 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_22.hex_a7.Def_syracuseSevenMod32New28Step14Wave6Chunk84Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave6_chunk84 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave6Chunk84Classes) :
    syracuseStep^[15] n < n := by sorry

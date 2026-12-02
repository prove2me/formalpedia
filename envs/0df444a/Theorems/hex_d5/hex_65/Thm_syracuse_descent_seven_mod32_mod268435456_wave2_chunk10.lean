-- Prove2me | Theorems.hex_d5.hex_65.Thm_syracuse_descent_seven_mod32_mod268435456_wave2_chunk10
-- name    : syracuse_descent_seven_mod32_mod268435456_wave2_chunk10
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T18:50:07.577603+00:00
-- url     : https://prove2.me/theorems/d565f745-faaf-5202-a2dd-e2a70ebece79
-- title:
--   Syracuse 15-step descent, wave 2 chunk 10 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 2 chunk 10 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_3a.hex_b8.Def_syracuseSevenMod32New28Step14Wave2Chunk10Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave2_chunk10 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave2Chunk10Classes) :
    syracuseStep^[15] n < n := by sorry

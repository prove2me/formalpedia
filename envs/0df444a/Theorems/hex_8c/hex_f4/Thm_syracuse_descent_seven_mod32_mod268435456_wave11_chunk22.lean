-- Prove2me | Theorems.hex_8c.hex_f4.Thm_syracuse_descent_seven_mod32_mod268435456_wave11_chunk22
-- name    : syracuse_descent_seven_mod32_mod268435456_wave11_chunk22
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T20:57:16.050404+00:00
-- url     : https://prove2.me/theorems/8cf43b9a-bf9a-56e5-8a26-76e015cf1da0
-- title:
--   Syracuse 15-step descent, wave 11 chunk 22 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 11 chunk 22 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_5e.hex_8b.Def_syracuseSevenMod32New28Step16Wave11Chunk22Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave11_chunk22 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave11Chunk22Classes) :
    syracuseStep^[17] n < n := by sorry

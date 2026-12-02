-- Prove2me | Theorems.hex_ca.hex_c2.Thm_syracuse_descent_seven_mod32_mod268435456_wave5_chunk61
-- name    : syracuse_descent_seven_mod32_mod268435456_wave5_chunk61
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T19:22:07.917043+00:00
-- url     : https://prove2.me/theorems/cac2d4b0-7453-54e0-8bbc-f1538cc83deb
-- title:
--   Syracuse 15-step descent, wave 5 chunk 61 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 5 chunk 61 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_62.hex_ec.Def_syracuseSevenMod32New28Step14Wave5Chunk61Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave5_chunk61 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave5Chunk61Classes) :
    syracuseStep^[15] n < n := by sorry

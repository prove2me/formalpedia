-- Prove2me | Theorems.hex_8f.hex_88.Thm_syracuse_descent_seven_mod32_mod268435456_wave17_chunk150
-- name    : syracuse_descent_seven_mod32_mod268435456_wave17_chunk150
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T22:07:55.202468+00:00
-- url     : https://prove2.me/theorems/8f885202-af21-571a-9cc2-dcf933fcabb5
-- title:
--   Syracuse 15-step descent, wave 17 chunk 150 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 17 chunk 150 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_fc.hex_44.Def_syracuseSevenMod32New28Step16Wave17Chunk150Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave17_chunk150 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave17Chunk150Classes) :
    syracuseStep^[17] n < n := by sorry

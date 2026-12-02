-- Prove2me | Theorems.hex_89.hex_08.Thm_syracuse_descent_seven_mod32_mod268435456_wave3_chunk22
-- name    : syracuse_descent_seven_mod32_mod268435456_wave3_chunk22
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T18:59:40.957274+00:00
-- url     : https://prove2.me/theorems/8908ba7d-b666-575b-affb-47f2983cbcee
-- title:
--   Syracuse 15-step descent, wave 3 chunk 22 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 3 chunk 22 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_cd.hex_e2.Def_syracuseSevenMod32New28Step14Wave3Chunk22Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave3_chunk22 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave3Chunk22Classes) :
    syracuseStep^[15] n < n := by sorry

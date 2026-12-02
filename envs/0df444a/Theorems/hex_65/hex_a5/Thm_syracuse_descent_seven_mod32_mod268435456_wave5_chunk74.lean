-- Prove2me | Theorems.hex_65.hex_a5.Thm_syracuse_descent_seven_mod32_mod268435456_wave5_chunk74
-- name    : syracuse_descent_seven_mod32_mod268435456_wave5_chunk74
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T19:22:09.502549+00:00
-- url     : https://prove2.me/theorems/65a50faf-dc64-596d-bcf9-d8ab4b4eafcc
-- title:
--   Syracuse 15-step descent, wave 5 chunk 74 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 5 chunk 74 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_ad.hex_71.Def_syracuseSevenMod32New28Step14Wave5Chunk74Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave5_chunk74 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave5Chunk74Classes) :
    syracuseStep^[15] n < n := by sorry

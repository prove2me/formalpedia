-- Prove2me | Theorems.hex_7b.hex_1b.Thm_syracuse_descent_seven_mod32_mod268435456_wave13_chunk74
-- name    : syracuse_descent_seven_mod32_mod268435456_wave13_chunk74
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T21:22:35.26115+00:00
-- url     : https://prove2.me/theorems/7b1b75fe-49df-5176-a800-8759c0694a38
-- title:
--   Syracuse 15-step descent, wave 13 chunk 74 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 13 chunk 74 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_4a.hex_ec.Def_syracuseSevenMod32New28Step16Wave13Chunk74Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave13_chunk74 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave13Chunk74Classes) :
    syracuseStep^[17] n < n := by sorry

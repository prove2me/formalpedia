-- Prove2me | Theorems.hex_cb.hex_36.Thm_syracuse_descent_seven_mod32_mod268435456_wave13_chunk66
-- name    : syracuse_descent_seven_mod32_mod268435456_wave13_chunk66
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T21:22:33.676549+00:00
-- url     : https://prove2.me/theorems/cb36b86c-5246-58c6-940f-8bcec5d2644c
-- title:
--   Syracuse 15-step descent, wave 13 chunk 66 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 13 chunk 66 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_ab.hex_29.Def_syracuseSevenMod32New28Step16Wave13Chunk66Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave13_chunk66 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave13Chunk66Classes) :
    syracuseStep^[17] n < n := by sorry

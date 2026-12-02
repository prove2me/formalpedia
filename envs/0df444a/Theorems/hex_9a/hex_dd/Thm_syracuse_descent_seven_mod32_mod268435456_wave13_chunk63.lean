-- Prove2me | Theorems.hex_9a.hex_dd.Thm_syracuse_descent_seven_mod32_mod268435456_wave13_chunk63
-- name    : syracuse_descent_seven_mod32_mod268435456_wave13_chunk63
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T21:22:33.778153+00:00
-- url     : https://prove2.me/theorems/9add832d-29fe-5b41-9d16-b94ce67cb4f1
-- title:
--   Syracuse 15-step descent, wave 13 chunk 63 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 13 chunk 63 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_df.hex_fe.Def_syracuseSevenMod32New28Step16Wave13Chunk63Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave13_chunk63 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave13Chunk63Classes) :
    syracuseStep^[17] n < n := by sorry

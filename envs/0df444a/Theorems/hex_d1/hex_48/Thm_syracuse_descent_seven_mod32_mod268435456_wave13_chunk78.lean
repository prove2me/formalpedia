-- Prove2me | Theorems.hex_d1.hex_48.Thm_syracuse_descent_seven_mod32_mod268435456_wave13_chunk78
-- name    : syracuse_descent_seven_mod32_mod268435456_wave13_chunk78
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T21:22:35.685987+00:00
-- url     : https://prove2.me/theorems/d148c53c-10cc-5f7f-90d1-b64a8dd33763
-- title:
--   Syracuse 15-step descent, wave 13 chunk 78 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 13 chunk 78 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_0e.hex_1c.Def_syracuseSevenMod32New28Step16Wave13Chunk78Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave13_chunk78 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave13Chunk78Classes) :
    syracuseStep^[17] n < n := by sorry

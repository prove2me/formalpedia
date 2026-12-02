-- Prove2me | Theorems.hex_53.hex_3e.Thm_syracuse_descent_seven_mod32_mod268435456_wave4_chunk45
-- name    : syracuse_descent_seven_mod32_mod268435456_wave4_chunk45
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T19:11:15.299149+00:00
-- url     : https://prove2.me/theorems/533ec4e0-7153-529f-b886-75ecaf78f9f3
-- title:
--   Syracuse 15-step descent, wave 4 chunk 45 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 4 chunk 45 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_23.hex_40.Def_syracuseSevenMod32New28Step14Wave4Chunk45Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave4_chunk45 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave4Chunk45Classes) :
    syracuseStep^[15] n < n := by sorry

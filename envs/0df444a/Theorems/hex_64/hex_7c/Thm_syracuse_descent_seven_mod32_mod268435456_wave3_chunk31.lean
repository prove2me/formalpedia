-- Prove2me | Theorems.hex_64.hex_7c.Thm_syracuse_descent_seven_mod32_mod268435456_wave3_chunk31
-- name    : syracuse_descent_seven_mod32_mod268435456_wave3_chunk31
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T18:59:42.275232+00:00
-- url     : https://prove2.me/theorems/647c00e6-4c93-5564-95d5-79f8a331fe8e
-- title:
--   Syracuse 15-step descent, wave 3 chunk 31 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 3 chunk 31 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_08.hex_f0.Def_syracuseSevenMod32New28Step14Wave3Chunk31Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave3_chunk31 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave3Chunk31Classes) :
    syracuseStep^[15] n < n := by sorry

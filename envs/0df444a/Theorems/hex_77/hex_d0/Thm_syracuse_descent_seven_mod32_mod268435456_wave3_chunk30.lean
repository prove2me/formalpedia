-- Prove2me | Theorems.hex_77.hex_d0.Thm_syracuse_descent_seven_mod32_mod268435456_wave3_chunk30
-- name    : syracuse_descent_seven_mod32_mod268435456_wave3_chunk30
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T18:59:42.276217+00:00
-- url     : https://prove2.me/theorems/77d0aef9-e7fa-53a2-b51d-9cb3dcde5af2
-- title:
--   Syracuse 15-step descent, wave 3 chunk 30 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 3 chunk 30 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_64.hex_ec.Def_syracuseSevenMod32New28Step14Wave3Chunk30Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave3_chunk30 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave3Chunk30Classes) :
    syracuseStep^[15] n < n := by sorry

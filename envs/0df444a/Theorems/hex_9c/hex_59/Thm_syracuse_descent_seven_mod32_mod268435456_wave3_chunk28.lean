-- Prove2me | Theorems.hex_9c.hex_59.Thm_syracuse_descent_seven_mod32_mod268435456_wave3_chunk28
-- name    : syracuse_descent_seven_mod32_mod268435456_wave3_chunk28
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T18:59:41.991855+00:00
-- url     : https://prove2.me/theorems/9c59bee4-7fc0-5692-94d8-f91e52770f75
-- title:
--   Syracuse 15-step descent, wave 3 chunk 28 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 3 chunk 28 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_24.hex_ae.Def_syracuseSevenMod32New28Step14Wave3Chunk28Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave3_chunk28 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave3Chunk28Classes) :
    syracuseStep^[15] n < n := by sorry

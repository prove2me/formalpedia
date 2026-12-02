-- Prove2me | Theorems.hex_52.hex_f3.Thm_syracuse_descent_seven_mod32_mod268435456_wave3_chunk32
-- name    : syracuse_descent_seven_mod32_mod268435456_wave3_chunk32
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T18:59:41.587453+00:00
-- url     : https://prove2.me/theorems/52f3e907-f37a-5ff5-a53f-f5e0691a5aa1
-- title:
--   Syracuse 15-step descent, wave 3 chunk 32 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 3 chunk 32 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_bf.hex_5d.Def_syracuseSevenMod32New28Step14Wave3Chunk32Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave3_chunk32 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave3Chunk32Classes) :
    syracuseStep^[15] n < n := by sorry

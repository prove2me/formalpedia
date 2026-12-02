-- Prove2me | Theorems.hex_9c.hex_fd.Thm_syracuse_descent_seven_mod32_mod268435456_wave3_chunk26
-- name    : syracuse_descent_seven_mod32_mod268435456_wave3_chunk26
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T18:59:41.903005+00:00
-- url     : https://prove2.me/theorems/9cfd1ef4-e3f2-5408-bb09-9dbd65e1faff
-- title:
--   Syracuse 15-step descent, wave 3 chunk 26 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 3 chunk 26 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_a0.hex_56.Def_syracuseSevenMod32New28Step14Wave3Chunk26Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave3_chunk26 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave3Chunk26Classes) :
    syracuseStep^[15] n < n := by sorry

-- Prove2me | Theorems.hex_59.hex_aa.Thm_syracuse_descent_seven_mod32_mod268435456_wave5_chunk63
-- name    : syracuse_descent_seven_mod32_mod268435456_wave5_chunk63
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T19:22:08.52549+00:00
-- url     : https://prove2.me/theorems/59aaf4b1-ef08-513a-bca7-e33184943715
-- title:
--   Syracuse 15-step descent, wave 5 chunk 63 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 5 chunk 63 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_3c.hex_11.Def_syracuseSevenMod32New28Step14Wave5Chunk63Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave5_chunk63 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave5Chunk63Classes) :
    syracuseStep^[15] n < n := by sorry

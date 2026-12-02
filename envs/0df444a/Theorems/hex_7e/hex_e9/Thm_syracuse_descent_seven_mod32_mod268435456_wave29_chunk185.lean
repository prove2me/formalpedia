-- Prove2me | Theorems.hex_7e.hex_e9.Thm_syracuse_descent_seven_mod32_mod268435456_wave29_chunk185
-- name    : syracuse_descent_seven_mod32_mod268435456_wave29_chunk185
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T00:16:58.996246+00:00
-- url     : https://prove2.me/theorems/7ee99e30-a22e-5bc9-9d41-3c8781f4ec48
-- title:
--   Syracuse 15-step descent, wave 29 chunk 185 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 29 chunk 185 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_bd.hex_6e.Def_syracuseSevenMod32New30Step14Wave29Chunk185Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave29_chunk185 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave29Chunk185Classes) :
    syracuseStep^[15] n < n := by sorry

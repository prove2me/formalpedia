-- Prove2me | Theorems.hex_84.hex_5a.Thm_syracuse_descent_seven_mod32_mod268435456_wave6_chunk97
-- name    : syracuse_descent_seven_mod32_mod268435456_wave6_chunk97
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T19:33:18.195857+00:00
-- url     : https://prove2.me/theorems/845a7df8-05cc-51e3-99f0-466e0008a6a1
-- title:
--   Syracuse 15-step descent, wave 6 chunk 97 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 6 chunk 97 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_c3.hex_fb.Def_syracuseSevenMod32New28Step14Wave6Chunk97Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave6_chunk97 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave6Chunk97Classes) :
    syracuseStep^[15] n < n := by sorry

-- Prove2me | Theorems.hex_8f.hex_60.Thm_syracuse_descent_seven_mod32_mod268435456_wave29_chunk196
-- name    : syracuse_descent_seven_mod32_mod268435456_wave29_chunk196
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T00:17:00.468499+00:00
-- url     : https://prove2.me/theorems/8f601304-3fb7-5b41-a42f-3045175cf112
-- title:
--   Syracuse 15-step descent, wave 29 chunk 196 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 29 chunk 196 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_01.hex_b0.Def_syracuseSevenMod32New30Step14Wave29Chunk196Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave29_chunk196 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave29Chunk196Classes) :
    syracuseStep^[15] n < n := by sorry

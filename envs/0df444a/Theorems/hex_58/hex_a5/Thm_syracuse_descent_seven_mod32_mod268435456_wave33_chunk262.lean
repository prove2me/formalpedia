-- Prove2me | Theorems.hex_58.hex_a5.Thm_syracuse_descent_seven_mod32_mod268435456_wave33_chunk262
-- name    : syracuse_descent_seven_mod32_mod268435456_wave33_chunk262
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T00:59:50.945199+00:00
-- url     : https://prove2.me/theorems/58a5e825-291a-5947-a97f-7c5bba2e9077
-- title:
--   Syracuse 15-step descent, wave 33 chunk 262 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 33 chunk 262 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_2a.hex_ff.Def_syracuseSevenMod32New30Step14Wave33Chunk262Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave33_chunk262 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave33Chunk262Classes) :
    syracuseStep^[15] n < n := by sorry

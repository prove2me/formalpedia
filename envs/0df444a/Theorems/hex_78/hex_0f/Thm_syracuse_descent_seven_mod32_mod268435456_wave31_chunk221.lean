-- Prove2me | Theorems.hex_78.hex_0f.Thm_syracuse_descent_seven_mod32_mod268435456_wave31_chunk221
-- name    : syracuse_descent_seven_mod32_mod268435456_wave31_chunk221
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T00:38:04.528815+00:00
-- url     : https://prove2.me/theorems/780fe7b0-e8ac-5af6-876f-cb2adb9b4c07
-- title:
--   Syracuse 15-step descent, wave 31 chunk 221 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 31 chunk 221 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_d0.hex_f4.Def_syracuseSevenMod32New30Step14Wave31Chunk221Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave31_chunk221 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave31Chunk221Classes) :
    syracuseStep^[15] n < n := by sorry

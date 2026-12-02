-- Prove2me | Theorems.hex_4b.hex_0c.Thm_syracuse_descent_seven_mod32_mod268435456_wave32_chunk247
-- name    : syracuse_descent_seven_mod32_mod268435456_wave32_chunk247
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T00:48:55.208755+00:00
-- url     : https://prove2.me/theorems/4b0caf18-1c53-5c0b-aacf-7520b7aedfb5
-- title:
--   Syracuse 15-step descent, wave 32 chunk 247 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 32 chunk 247 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_3e.hex_72.Def_syracuseSevenMod32New30Step14Wave32Chunk247Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave32_chunk247 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave32Chunk247Classes) :
    syracuseStep^[15] n < n := by sorry

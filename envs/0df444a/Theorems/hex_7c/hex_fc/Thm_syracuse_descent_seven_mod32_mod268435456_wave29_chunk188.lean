-- Prove2me | Theorems.hex_7c.hex_fc.Thm_syracuse_descent_seven_mod32_mod268435456_wave29_chunk188
-- name    : syracuse_descent_seven_mod32_mod268435456_wave29_chunk188
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T00:16:59.442165+00:00
-- url     : https://prove2.me/theorems/7cfc2b2a-618b-59e3-aa89-2ec7c4043054
-- title:
--   Syracuse 15-step descent, wave 29 chunk 188 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 29 chunk 188 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_8e.hex_25.Def_syracuseSevenMod32New30Step14Wave29Chunk188Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave29_chunk188 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave29Chunk188Classes) :
    syracuseStep^[15] n < n := by sorry

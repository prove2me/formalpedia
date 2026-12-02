-- Prove2me | Theorems.hex_85.hex_34.Thm_syracuse_descent_seven_mod32_mod268435456_wave35_chunk309
-- name    : syracuse_descent_seven_mod32_mod268435456_wave35_chunk309
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T01:22:26.30474+00:00
-- url     : https://prove2.me/theorems/8534bc2a-1350-5465-9403-cfab54daee68
-- title:
--   Syracuse 15-step descent, wave 35 chunk 309 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 35 chunk 309 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_60.hex_7c.Def_syracuseSevenMod32New30Step14Wave35Chunk309Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave35_chunk309 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave35Chunk309Classes) :
    syracuseStep^[15] n < n := by sorry

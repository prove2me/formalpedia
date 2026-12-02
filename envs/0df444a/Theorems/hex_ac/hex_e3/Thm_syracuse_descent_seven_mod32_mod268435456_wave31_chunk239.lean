-- Prove2me | Theorems.hex_ac.hex_e3.Thm_syracuse_descent_seven_mod32_mod268435456_wave31_chunk239
-- name    : syracuse_descent_seven_mod32_mod268435456_wave31_chunk239
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T00:38:06.996813+00:00
-- url     : https://prove2.me/theorems/ace37c42-7ac4-515b-aed6-6f4033da426a
-- title:
--   Syracuse 15-step descent, wave 31 chunk 239 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 31 chunk 239 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_e8.hex_ef.Def_syracuseSevenMod32New30Step14Wave31Chunk239Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave31_chunk239 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave31Chunk239Classes) :
    syracuseStep^[15] n < n := by sorry

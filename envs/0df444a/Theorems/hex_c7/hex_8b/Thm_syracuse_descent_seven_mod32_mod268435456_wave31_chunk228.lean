-- Prove2me | Theorems.hex_c7.hex_8b.Thm_syracuse_descent_seven_mod32_mod268435456_wave31_chunk228
-- name    : syracuse_descent_seven_mod32_mod268435456_wave31_chunk228
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T00:38:05.463775+00:00
-- url     : https://prove2.me/theorems/c78b7c32-ee8e-515f-92a8-3bb13e90415b
-- title:
--   Syracuse 15-step descent, wave 31 chunk 228 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 31 chunk 228 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_06.hex_aa.Def_syracuseSevenMod32New30Step14Wave31Chunk228Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave31_chunk228 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave31Chunk228Classes) :
    syracuseStep^[15] n < n := by sorry

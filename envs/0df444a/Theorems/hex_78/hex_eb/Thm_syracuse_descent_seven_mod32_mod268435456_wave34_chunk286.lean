-- Prove2me | Theorems.hex_78.hex_eb.Thm_syracuse_descent_seven_mod32_mod268435456_wave34_chunk286
-- name    : syracuse_descent_seven_mod32_mod268435456_wave34_chunk286
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T01:11:02.533223+00:00
-- url     : https://prove2.me/theorems/78eb3be5-621b-5d24-ae55-59c55c4f0529
-- title:
--   Syracuse 15-step descent, wave 34 chunk 286 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 34 chunk 286 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_12.hex_1a.Def_syracuseSevenMod32New30Step14Wave34Chunk286Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave34_chunk286 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave34Chunk286Classes) :
    syracuseStep^[15] n < n := by sorry

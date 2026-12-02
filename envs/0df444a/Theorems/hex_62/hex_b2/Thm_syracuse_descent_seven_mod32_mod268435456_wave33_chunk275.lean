-- Prove2me | Theorems.hex_62.hex_b2.Thm_syracuse_descent_seven_mod32_mod268435456_wave33_chunk275
-- name    : syracuse_descent_seven_mod32_mod268435456_wave33_chunk275
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T00:59:52.72928+00:00
-- url     : https://prove2.me/theorems/62b2d7ed-5bb9-5602-9b5f-a24138a98f42
-- title:
--   Syracuse 15-step descent, wave 33 chunk 275 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 33 chunk 275 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_da.hex_16.Def_syracuseSevenMod32New30Step14Wave33Chunk275Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave33_chunk275 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave33Chunk275Classes) :
    syracuseStep^[15] n < n := by sorry

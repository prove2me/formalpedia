-- Prove2me | Theorems.hex_62.hex_31.Thm_syracuse_descent_seven_mod32_mod268435456_wave22_chunk51
-- name    : syracuse_descent_seven_mod32_mod268435456_wave22_chunk51
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T23:06:55.26153+00:00
-- url     : https://prove2.me/theorems/6231bbfc-b7e6-58f8-9834-324e09dd1c85
-- title:
--   Syracuse 15-step descent, wave 22 chunk 51 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 22 chunk 51 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_ee.hex_2b.Def_syracuseSevenMod32New30Step14Wave22Chunk51Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave22_chunk51 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave22Chunk51Classes) :
    syracuseStep^[15] n < n := by sorry

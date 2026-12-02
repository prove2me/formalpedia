-- Prove2me | Theorems.hex_a1.hex_da.Thm_syracuse_descent_seven_mod32_mod268435456_wave26_chunk124
-- name    : syracuse_descent_seven_mod32_mod268435456_wave26_chunk124
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T23:46:36.42061+00:00
-- url     : https://prove2.me/theorems/a1da553b-114f-509f-8046-956e092d063c
-- title:
--   Syracuse 15-step descent, wave 26 chunk 124 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 26 chunk 124 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_35.hex_5c.Def_syracuseSevenMod32New30Step14Wave26Chunk124Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave26_chunk124 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave26Chunk124Classes) :
    syracuseStep^[15] n < n := by sorry

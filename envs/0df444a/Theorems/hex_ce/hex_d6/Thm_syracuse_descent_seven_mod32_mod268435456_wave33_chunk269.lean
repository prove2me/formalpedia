-- Prove2me | Theorems.hex_ce.hex_d6.Thm_syracuse_descent_seven_mod32_mod268435456_wave33_chunk269
-- name    : syracuse_descent_seven_mod32_mod268435456_wave33_chunk269
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T00:59:51.765207+00:00
-- url     : https://prove2.me/theorems/ced61155-0bad-551f-b6e6-c5815fec7857
-- title:
--   Syracuse 15-step descent, wave 33 chunk 269 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 33 chunk 269 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_69.hex_48.Def_syracuseSevenMod32New30Step14Wave33Chunk269Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave33_chunk269 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave33Chunk269Classes) :
    syracuseStep^[15] n < n := by sorry

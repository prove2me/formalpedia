-- Prove2me | Theorems.hex_cc.hex_8e.Thm_syracuse_descent_seven_mod32_mod268435456_wave34_chunk295
-- name    : syracuse_descent_seven_mod32_mod268435456_wave34_chunk295
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T01:11:03.563752+00:00
-- url     : https://prove2.me/theorems/cc8e9204-9ba7-52bd-915c-65aedd7541ff
-- title:
--   Syracuse 15-step descent, wave 34 chunk 295 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 34 chunk 295 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_1a.hex_ee.Def_syracuseSevenMod32New30Step14Wave34Chunk295Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave34_chunk295 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave34Chunk295Classes) :
    syracuseStep^[15] n < n := by sorry

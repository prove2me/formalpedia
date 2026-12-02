-- Prove2me | Theorems.hex_97.hex_b8.Thm_syracuse_descent_seven_mod32_mod268435456_wave22_chunk42
-- name    : syracuse_descent_seven_mod32_mod268435456_wave22_chunk42
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T23:06:53.952814+00:00
-- url     : https://prove2.me/theorems/97b8657c-7f80-5345-8da5-76bb5e1b12fc
-- title:
--   Syracuse 15-step descent, wave 22 chunk 42 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 22 chunk 42 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_4c.hex_55.Def_syracuseSevenMod32New30Step14Wave22Chunk42Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave22_chunk42 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave22Chunk42Classes) :
    syracuseStep^[15] n < n := by sorry

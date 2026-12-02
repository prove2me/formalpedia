-- Prove2me | Theorems.hex_a7.hex_74.Thm_syracuse_descent_seven_mod32_mod268435456_wave23_chunk64
-- name    : syracuse_descent_seven_mod32_mod268435456_wave23_chunk64
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T23:16:45.511563+00:00
-- url     : https://prove2.me/theorems/a774a77f-dc06-5984-a01a-c49cd7d95248
-- title:
--   Syracuse 15-step descent, wave 23 chunk 64 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 23 chunk 64 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_fe.hex_82.Def_syracuseSevenMod32New30Step14Wave23Chunk64Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave23_chunk64 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave23Chunk64Classes) :
    syracuseStep^[15] n < n := by sorry

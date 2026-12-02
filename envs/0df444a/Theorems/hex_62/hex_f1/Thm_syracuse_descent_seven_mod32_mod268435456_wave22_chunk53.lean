-- Prove2me | Theorems.hex_62.hex_f1.Thm_syracuse_descent_seven_mod32_mod268435456_wave22_chunk53
-- name    : syracuse_descent_seven_mod32_mod268435456_wave22_chunk53
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T23:06:55.61619+00:00
-- url     : https://prove2.me/theorems/62f11664-bc76-5920-9d6a-90698d936baf
-- title:
--   Syracuse 15-step descent, wave 22 chunk 53 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 22 chunk 53 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_a1.hex_c0.Def_syracuseSevenMod32New30Step14Wave22Chunk53Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave22_chunk53 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave22Chunk53Classes) :
    syracuseStep^[15] n < n := by sorry

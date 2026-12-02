-- Prove2me | Theorems.hex_c7.hex_2a.Thm_syracuse_descent_seven_mod32_mod268435456_wave24_chunk87
-- name    : syracuse_descent_seven_mod32_mod268435456_wave24_chunk87
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T23:26:34.725329+00:00
-- url     : https://prove2.me/theorems/c72ac2f8-5191-5b17-9784-053ffb54e54a
-- title:
--   Syracuse 15-step descent, wave 24 chunk 87 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 24 chunk 87 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_b2.hex_40.Def_syracuseSevenMod32New30Step14Wave24Chunk87Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave24_chunk87 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave24Chunk87Classes) :
    syracuseStep^[15] n < n := by sorry

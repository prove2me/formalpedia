-- Prove2me | Theorems.hex_80.hex_b7.Thm_syracuse_descent_seven_mod32_mod268435456_wave21_chunk39
-- name    : syracuse_descent_seven_mod32_mod268435456_wave21_chunk39
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T22:55:59.32684+00:00
-- url     : https://prove2.me/theorems/80b7f19a-0af7-52c9-9d0a-456845285d9a
-- title:
--   Syracuse 15-step descent, wave 21 chunk 39 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 21 chunk 39 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_87.hex_51.Def_syracuseSevenMod32New30Step14Wave21Chunk39Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave21_chunk39 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave21Chunk39Classes) :
    syracuseStep^[15] n < n := by sorry

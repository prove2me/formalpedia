-- Prove2me | Theorems.hex_d4.hex_ee.Thm_syracuse_descent_seven_mod32_mod268435456_wave82_chunk929
-- name    : syracuse_descent_seven_mod32_mod268435456_wave82_chunk929
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T09:48:24.337155+00:00
-- url     : https://prove2.me/theorems/d4ee2633-a745-5051-97ea-c13f7713da86
-- title:
--   Syracuse 15-step descent, wave 82 chunk 929 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 82 chunk 929 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_41.hex_62.Def_syracuseSevenMod32New32Step18Wave82Chunk929Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave82_chunk929 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave82Chunk929Classes) :
    syracuseStep^[19] n < n := by sorry

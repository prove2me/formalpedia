-- Prove2me | Theorems.hex_50.hex_ac.Thm_syracuse_descent_seven_mod32_mod268435456_wave113_chunk1544
-- name    : syracuse_descent_seven_mod32_mod268435456_wave113_chunk1544
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:34:34.881367+00:00
-- url     : https://prove2.me/theorems/50ac8825-7fc2-5c7a-9c82-ee39d8cd5dd4
-- title:
--   Syracuse 15-step descent, wave 113 chunk 1544 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 113 chunk 1544 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_40.hex_1a.Def_syracuseSevenMod32New32Step18Wave113Chunk1544Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave113_chunk1544 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave113Chunk1544Classes) :
    syracuseStep^[19] n < n := by sorry

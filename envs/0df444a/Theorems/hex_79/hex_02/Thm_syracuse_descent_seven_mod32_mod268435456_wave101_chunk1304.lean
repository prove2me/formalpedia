-- Prove2me | Theorems.hex_79.hex_02.Thm_syracuse_descent_seven_mod32_mod268435456_wave101_chunk1304
-- name    : syracuse_descent_seven_mod32_mod268435456_wave101_chunk1304
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T13:18:15.449651+00:00
-- url     : https://prove2.me/theorems/79025642-6308-510c-8489-23c2bf5717cd
-- title:
--   Syracuse 15-step descent, wave 101 chunk 1304 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 101 chunk 1304 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_28.hex_e1.Def_syracuseSevenMod32New32Step18Wave101Chunk1304Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave101_chunk1304 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave101Chunk1304Classes) :
    syracuseStep^[19] n < n := by sorry

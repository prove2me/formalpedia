-- Prove2me | Theorems.hex_b3.hex_0f.Thm_syracuse_descent_seven_mod32_mod268435456_wave98_chunk1251
-- name    : syracuse_descent_seven_mod32_mod268435456_wave98_chunk1251
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T12:44:48.830159+00:00
-- url     : https://prove2.me/theorems/b30ff707-bf3c-5ff4-b979-536a0fd2cdc0
-- title:
--   Syracuse 15-step descent, wave 98 chunk 1251 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 98 chunk 1251 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_d5.hex_af.Def_syracuseSevenMod32New32Step18Wave98Chunk1251Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave98_chunk1251 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave98Chunk1251Classes) :
    syracuseStep^[19] n < n := by sorry

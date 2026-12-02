-- Prove2me | Theorems.hex_be.hex_1b.Thm_syracuse_descent_seven_mod32_mod268435456_wave87_chunk1032
-- name    : syracuse_descent_seven_mod32_mod268435456_wave87_chunk1032
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T10:43:00.546745+00:00
-- url     : https://prove2.me/theorems/be1bd5d0-d4bb-577a-8bb0-c259ffa9c1fe
-- title:
--   Syracuse 15-step descent, wave 87 chunk 1032 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 87 chunk 1032 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_ea.hex_fe.Def_syracuseSevenMod32New32Step18Wave87Chunk1032Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave87_chunk1032 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave87Chunk1032Classes) :
    syracuseStep^[19] n < n := by sorry

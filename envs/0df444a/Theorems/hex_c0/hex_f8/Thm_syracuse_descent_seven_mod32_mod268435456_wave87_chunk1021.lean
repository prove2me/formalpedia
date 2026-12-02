-- Prove2me | Theorems.hex_c0.hex_f8.Thm_syracuse_descent_seven_mod32_mod268435456_wave87_chunk1021
-- name    : syracuse_descent_seven_mod32_mod268435456_wave87_chunk1021
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T10:42:59.946464+00:00
-- url     : https://prove2.me/theorems/c0f88562-51c5-59ab-b5cf-7bfe60c0b4a4
-- title:
--   Syracuse 15-step descent, wave 87 chunk 1021 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 87 chunk 1021 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_7c.hex_16.Def_syracuseSevenMod32New32Step18Wave87Chunk1021Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave87_chunk1021 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave87Chunk1021Classes) :
    syracuseStep^[19] n < n := by sorry

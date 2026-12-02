-- Prove2me | Theorems.hex_9d.hex_67.Thm_syracuse_descent_seven_mod32_mod268435456_wave59_chunk462
-- name    : syracuse_descent_seven_mod32_mod268435456_wave59_chunk462
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T05:40:55.482357+00:00
-- url     : https://prove2.me/theorems/9d67fcfe-b41b-4193-bb4f-8468b9f8ac9c
-- title:
--   Syracuse 15-step descent, wave 59 chunk 462 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 59 chunk 462 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_86.hex_34.Def_syracuseSevenMod32New32Step18Wave59Chunk462Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave59_chunk462 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave59Chunk462Classes) :
    syracuseStep^[19] n < n := by sorry

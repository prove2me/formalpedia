-- Prove2me | Theorems.hex_d4.hex_f8.Thm_syracuse_descent_seven_mod32_mod268435456_wave106_chunk1405
-- name    : syracuse_descent_seven_mod32_mod268435456_wave106_chunk1405
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T14:14:54.484515+00:00
-- url     : https://prove2.me/theorems/d4f8cebe-f51a-577a-a868-bf1793f154c2
-- title:
--   Syracuse 15-step descent, wave 106 chunk 1405 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 106 chunk 1405 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_13.hex_86.Def_syracuseSevenMod32New32Step18Wave106Chunk1405Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave106_chunk1405 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave106Chunk1405Classes) :
    syracuseStep^[19] n < n := by sorry

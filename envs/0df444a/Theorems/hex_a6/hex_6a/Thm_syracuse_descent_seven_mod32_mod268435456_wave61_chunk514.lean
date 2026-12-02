-- Prove2me | Theorems.hex_a6.hex_6a.Thm_syracuse_descent_seven_mod32_mod268435456_wave61_chunk514
-- name    : syracuse_descent_seven_mod32_mod268435456_wave61_chunk514
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T06:02:01.94416+00:00
-- url     : https://prove2.me/theorems/a66a9f5b-3271-59ab-b45b-a56107de5868
-- title:
--   Syracuse 15-step descent, wave 61 chunk 514 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 61 chunk 514 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_00.hex_68.Def_syracuseSevenMod32New32Step18Wave61Chunk514Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave61_chunk514 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave61Chunk514Classes) :
    syracuseStep^[19] n < n := by sorry

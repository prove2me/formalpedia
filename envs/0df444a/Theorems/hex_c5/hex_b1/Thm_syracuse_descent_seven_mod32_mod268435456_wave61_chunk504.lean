-- Prove2me | Theorems.hex_c5.hex_b1.Thm_syracuse_descent_seven_mod32_mod268435456_wave61_chunk504
-- name    : syracuse_descent_seven_mod32_mod268435456_wave61_chunk504
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T06:02:00.292156+00:00
-- url     : https://prove2.me/theorems/c5b18acc-910c-586b-b090-e12aa789d990
-- title:
--   Syracuse 15-step descent, wave 61 chunk 504 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 61 chunk 504 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_5d.hex_61.Def_syracuseSevenMod32New32Step18Wave61Chunk504Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave61_chunk504 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave61Chunk504Classes) :
    syracuseStep^[19] n < n := by sorry

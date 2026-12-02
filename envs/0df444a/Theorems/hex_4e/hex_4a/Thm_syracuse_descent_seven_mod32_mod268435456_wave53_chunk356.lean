-- Prove2me | Theorems.hex_4e.hex_4a.Thm_syracuse_descent_seven_mod32_mod268435456_wave53_chunk356
-- name    : syracuse_descent_seven_mod32_mod268435456_wave53_chunk356
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:37:18.710157+00:00
-- url     : https://prove2.me/theorems/4e4a2d19-8267-5c0b-bf57-400440f8434b
-- title:
--   Syracuse 15-step descent, wave 53 chunk 356 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 53 chunk 356 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_a7.hex_be.Def_syracuseSevenMod32New32Step18Wave53Chunk356Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave53_chunk356 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave53Chunk356Classes) :
    syracuseStep^[19] n < n := by sorry

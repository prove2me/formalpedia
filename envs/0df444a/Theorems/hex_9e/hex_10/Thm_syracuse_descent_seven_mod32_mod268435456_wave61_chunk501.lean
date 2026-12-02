-- Prove2me | Theorems.hex_9e.hex_10.Thm_syracuse_descent_seven_mod32_mod268435456_wave61_chunk501
-- name    : syracuse_descent_seven_mod32_mod268435456_wave61_chunk501
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T06:01:59.56659+00:00
-- url     : https://prove2.me/theorems/9e100ba5-3788-5811-9835-475af0bf9ba4
-- title:
--   Syracuse 15-step descent, wave 61 chunk 501 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 61 chunk 501 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_15.hex_66.Def_syracuseSevenMod32New32Step18Wave61Chunk501Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave61_chunk501 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave61Chunk501Classes) :
    syracuseStep^[19] n < n := by sorry

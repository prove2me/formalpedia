-- Prove2me | Theorems.hex_6c.hex_d5.Thm_syracuse_descent_seven_mod32_mod268435456_wave59_chunk466
-- name    : syracuse_descent_seven_mod32_mod268435456_wave59_chunk466
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T05:40:53.208575+00:00
-- url     : https://prove2.me/theorems/6cd5c313-c1cf-5307-b8b2-6da1b0d1bf2c
-- title:
--   Syracuse 15-step descent, wave 59 chunk 466 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 59 chunk 466 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_f2.hex_66.Def_syracuseSevenMod32New32Step18Wave59Chunk466Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave59_chunk466 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave59Chunk466Classes) :
    syracuseStep^[19] n < n := by sorry

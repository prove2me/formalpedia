-- Prove2me | Theorems.hex_50.hex_36.Thm_syracuse_descent_seven_mod32_mod268435456_wave54_chunk380
-- name    : syracuse_descent_seven_mod32_mod268435456_wave54_chunk380
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:47:49.475308+00:00
-- url     : https://prove2.me/theorems/5036cea8-3213-5ca3-8c2f-2a1eaf11237f
-- title:
--   Syracuse 15-step descent, wave 54 chunk 380 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 54 chunk 380 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_83.hex_f8.Def_syracuseSevenMod32New32Step18Wave54Chunk380Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave54_chunk380 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave54Chunk380Classes) :
    syracuseStep^[19] n < n := by sorry

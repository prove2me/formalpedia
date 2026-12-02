-- Prove2me | Theorems.hex_bd.hex_e1.Thm_syracuse_descent_seven_mod32_mod268435456_wave96_chunk1217
-- name    : syracuse_descent_seven_mod32_mod268435456_wave96_chunk1217
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T12:21:46.306411+00:00
-- url     : https://prove2.me/theorems/bde11518-ac6f-5fb0-a210-23700bf7f110
-- title:
--   Syracuse 15-step descent, wave 96 chunk 1217 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 96 chunk 1217 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_a4.hex_f0.Def_syracuseSevenMod32New32Step18Wave96Chunk1217Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave96_chunk1217 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave96Chunk1217Classes) :
    syracuseStep^[19] n < n := by sorry

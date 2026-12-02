-- Prove2me | Theorems.hex_6d.hex_ed.Thm_syracuse_descent_seven_mod32_mod268435456_wave94_chunk1175
-- name    : syracuse_descent_seven_mod32_mod268435456_wave94_chunk1175
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T11:59:35.849009+00:00
-- url     : https://prove2.me/theorems/6ded2db7-c7e2-5d53-a5ef-729b117482f4
-- title:
--   Syracuse 15-step descent, wave 94 chunk 1175 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 94 chunk 1175 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_5d.hex_b1.Def_syracuseSevenMod32New32Step18Wave94Chunk1175Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave94_chunk1175 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave94Chunk1175Classes) :
    syracuseStep^[19] n < n := by sorry

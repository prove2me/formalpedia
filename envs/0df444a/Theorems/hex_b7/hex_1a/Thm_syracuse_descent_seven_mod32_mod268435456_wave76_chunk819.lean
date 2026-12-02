-- Prove2me | Theorems.hex_b7.hex_1a.Thm_syracuse_descent_seven_mod32_mod268435456_wave76_chunk819
-- name    : syracuse_descent_seven_mod32_mod268435456_wave76_chunk819
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T08:42:08.025303+00:00
-- url     : https://prove2.me/theorems/b71a2636-305f-5205-9f33-04b6f5a6b8d2
-- title:
--   Syracuse 15-step descent, wave 76 chunk 819 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 76 chunk 819 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_bb.hex_bd.Def_syracuseSevenMod32New32Step18Wave76Chunk819Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave76_chunk819 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave76Chunk819Classes) :
    syracuseStep^[19] n < n := by sorry

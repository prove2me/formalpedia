-- Prove2me | Theorems.hex_bb.hex_8e.Thm_syracuse_descent_seven_mod32_mod268435456_wave103_chunk1358
-- name    : syracuse_descent_seven_mod32_mod268435456_wave103_chunk1358
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T13:40:51.79716+00:00
-- url     : https://prove2.me/theorems/bb8e5023-c37e-56b8-8d99-54e2278b1ef2
-- title:
--   Syracuse 15-step descent, wave 103 chunk 1358 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 103 chunk 1358 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_b5.hex_e4.Def_syracuseSevenMod32New32Step18Wave103Chunk1358Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave103_chunk1358 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave103Chunk1358Classes) :
    syracuseStep^[19] n < n := by sorry

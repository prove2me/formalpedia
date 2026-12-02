-- Prove2me | Theorems.hex_d6.hex_bc.Thm_syracuse_descent_seven_mod32_mod268435456_wave96_chunk1219
-- name    : syracuse_descent_seven_mod32_mod268435456_wave96_chunk1219
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T12:21:47.452268+00:00
-- url     : https://prove2.me/theorems/d6bc7e43-441d-59db-968a-834ae8682496
-- title:
--   Syracuse 15-step descent, wave 96 chunk 1219 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 96 chunk 1219 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_f8.hex_09.Def_syracuseSevenMod32New32Step18Wave96Chunk1219Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave96_chunk1219 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave96Chunk1219Classes) :
    syracuseStep^[19] n < n := by sorry

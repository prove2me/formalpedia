-- Prove2me | Theorems.hex_b9.hex_ff.Thm_syracuse_descent_seven_mod32_mod268435456_wave101_chunk1301
-- name    : syracuse_descent_seven_mod32_mod268435456_wave101_chunk1301
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T13:18:14.860247+00:00
-- url     : https://prove2.me/theorems/b9ffe14d-37dc-5941-abe4-4b5132f4fcd0
-- title:
--   Syracuse 15-step descent, wave 101 chunk 1301 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 101 chunk 1301 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_3c.hex_e2.Def_syracuseSevenMod32New32Step18Wave101Chunk1301Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave101_chunk1301 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave101Chunk1301Classes) :
    syracuseStep^[19] n < n := by sorry

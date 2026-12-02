-- Prove2me | Theorems.hex_8f.hex_d6.Thm_syracuse_descent_seven_mod32_mod268435456_wave77_chunk831
-- name    : syracuse_descent_seven_mod32_mod268435456_wave77_chunk831
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T08:52:33.944253+00:00
-- url     : https://prove2.me/theorems/8fd66c15-6fa3-54f6-8fdd-e833ac8936a0
-- title:
--   Syracuse 15-step descent, wave 77 chunk 831 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 77 chunk 831 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_c8.hex_b5.Def_syracuseSevenMod32New32Step18Wave77Chunk831Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave77_chunk831 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave77Chunk831Classes) :
    syracuseStep^[19] n < n := by sorry

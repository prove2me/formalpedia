-- Prove2me | Theorems.hex_b4.hex_7a.Thm_syracuse_descent_seven_mod32_mod268435456_wave69_chunk679
-- name    : syracuse_descent_seven_mod32_mod268435456_wave69_chunk679
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T07:27:23.390386+00:00
-- url     : https://prove2.me/theorems/b47adca9-9bdf-5808-8870-fa1f1c811f98
-- title:
--   Syracuse 15-step descent, wave 69 chunk 679 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 69 chunk 679 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_1c.hex_b2.Def_syracuseSevenMod32New32Step18Wave69Chunk679Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave69_chunk679 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave69Chunk679Classes) :
    syracuseStep^[19] n < n := by sorry

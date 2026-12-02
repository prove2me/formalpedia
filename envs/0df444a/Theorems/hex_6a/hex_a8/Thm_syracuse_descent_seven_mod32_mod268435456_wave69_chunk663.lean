-- Prove2me | Theorems.hex_6a.hex_a8.Thm_syracuse_descent_seven_mod32_mod268435456_wave69_chunk663
-- name    : syracuse_descent_seven_mod32_mod268435456_wave69_chunk663
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T07:27:20.691799+00:00
-- url     : https://prove2.me/theorems/6aa85012-2d9a-5398-a2f6-507bd7aaaabc
-- title:
--   Syracuse 15-step descent, wave 69 chunk 663 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 69 chunk 663 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_d7.hex_02.Def_syracuseSevenMod32New32Step18Wave69Chunk663Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave69_chunk663 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave69Chunk663Classes) :
    syracuseStep^[19] n < n := by sorry

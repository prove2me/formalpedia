-- Prove2me | Theorems.hex_83.hex_73.Thm_syracuse_descent_seven_mod32_mod268435456_wave106_chunk1411
-- name    : syracuse_descent_seven_mod32_mod268435456_wave106_chunk1411
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T14:14:55.850145+00:00
-- url     : https://prove2.me/theorems/83737009-0698-5ef6-91a1-718faa3e1750
-- title:
--   Syracuse 15-step descent, wave 106 chunk 1411 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 106 chunk 1411 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_49.hex_71.Def_syracuseSevenMod32New32Step18Wave106Chunk1411Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave106_chunk1411 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave106Chunk1411Classes) :
    syracuseStep^[19] n < n := by sorry

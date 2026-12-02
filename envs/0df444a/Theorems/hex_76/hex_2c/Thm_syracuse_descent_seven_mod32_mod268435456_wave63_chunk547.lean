-- Prove2me | Theorems.hex_76.hex_2c.Thm_syracuse_descent_seven_mod32_mod268435456_wave63_chunk547
-- name    : syracuse_descent_seven_mod32_mod268435456_wave63_chunk547
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T06:23:08.426236+00:00
-- url     : https://prove2.me/theorems/762c5db1-046c-5085-b9d7-437f53088a09
-- title:
--   Syracuse 15-step descent, wave 63 chunk 547 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 63 chunk 547 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_ea.hex_7e.Def_syracuseSevenMod32New32Step18Wave63Chunk547Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave63_chunk547 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave63Chunk547Classes) :
    syracuseStep^[19] n < n := by sorry

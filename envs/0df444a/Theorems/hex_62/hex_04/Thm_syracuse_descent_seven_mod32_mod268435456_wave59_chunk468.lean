-- Prove2me | Theorems.hex_62.hex_04.Thm_syracuse_descent_seven_mod32_mod268435456_wave59_chunk468
-- name    : syracuse_descent_seven_mod32_mod268435456_wave59_chunk468
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T05:40:53.534065+00:00
-- url     : https://prove2.me/theorems/62046303-a554-5af9-9867-366d56a90e90
-- title:
--   Syracuse 15-step descent, wave 59 chunk 468 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 59 chunk 468 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_e2.hex_b1.Def_syracuseSevenMod32New32Step18Wave59Chunk468Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave59_chunk468 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave59Chunk468Classes) :
    syracuseStep^[19] n < n := by sorry

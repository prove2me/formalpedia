-- Prove2me | Theorems.hex_5f.hex_23.Thm_syracuse_descent_seven_mod32_mod268435456_wave76_chunk817
-- name    : syracuse_descent_seven_mod32_mod268435456_wave76_chunk817
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T08:42:07.155654+00:00
-- url     : https://prove2.me/theorems/5f23984e-b56c-5445-a62a-b901dad67deb
-- title:
--   Syracuse 15-step descent, wave 76 chunk 817 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 76 chunk 817 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_7a.hex_a1.Def_syracuseSevenMod32New32Step18Wave76Chunk817Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave76_chunk817 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave76Chunk817Classes) :
    syracuseStep^[19] n < n := by sorry

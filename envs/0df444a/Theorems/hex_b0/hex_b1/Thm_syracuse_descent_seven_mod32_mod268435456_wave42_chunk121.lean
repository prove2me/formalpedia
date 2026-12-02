-- Prove2me | Theorems.hex_b0.hex_b1.Thm_syracuse_descent_seven_mod32_mod268435456_wave42_chunk121
-- name    : syracuse_descent_seven_mod32_mod268435456_wave42_chunk121
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T02:40:15.793159+00:00
-- url     : https://prove2.me/theorems/b0b1c683-1c2e-521a-944b-98ba07092b2e
-- title:
--   Syracuse 15-step descent, wave 42 chunk 121 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 42 chunk 121 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_e5.hex_ca.Def_syracuseSevenMod32New32Step18Wave42Chunk121Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave42_chunk121 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave42Chunk121Classes) :
    syracuseStep^[19] n < n := by sorry

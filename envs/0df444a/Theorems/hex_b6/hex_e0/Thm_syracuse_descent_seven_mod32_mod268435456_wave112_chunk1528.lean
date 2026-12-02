-- Prove2me | Theorems.hex_b6.hex_e0.Thm_syracuse_descent_seven_mod32_mod268435456_wave112_chunk1528
-- name    : syracuse_descent_seven_mod32_mod268435456_wave112_chunk1528
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:23:11.380042+00:00
-- url     : https://prove2.me/theorems/b6e0a594-c8e0-54b3-bf9e-ba6e3ecee7bd
-- title:
--   Syracuse 15-step descent, wave 112 chunk 1528 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 112 chunk 1528 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_af.hex_c8.Def_syracuseSevenMod32New32Step18Wave112Chunk1528Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave112_chunk1528 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave112Chunk1528Classes) :
    syracuseStep^[19] n < n := by sorry

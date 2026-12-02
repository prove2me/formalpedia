-- Prove2me | Theorems.hex_69.hex_b1.Thm_syracuse_descent_seven_mod32_mod268435456_wave80_chunk900
-- name    : syracuse_descent_seven_mod32_mod268435456_wave80_chunk900
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T09:25:00.762853+00:00
-- url     : https://prove2.me/theorems/69b1d006-3c8b-5d4a-956e-de6816637e23
-- title:
--   Syracuse 15-step descent, wave 80 chunk 900 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 80 chunk 900 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_7a.hex_07.Def_syracuseSevenMod32New32Step18Wave80Chunk900Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave80_chunk900 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave80Chunk900Classes) :
    syracuseStep^[19] n < n := by sorry

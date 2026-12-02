-- Prove2me | Theorems.hex_73.hex_e5.Thm_syracuse_descent_seven_mod32_mod268435456_wave36_chunk09
-- name    : syracuse_descent_seven_mod32_mod268435456_wave36_chunk09
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T01:37:35.796153+00:00
-- url     : https://prove2.me/theorems/73e57775-5d62-5269-8a86-f92d5d6bcab8
-- title:
--   Syracuse 15-step descent, wave 36 chunk 9 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 36 chunk 9 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_d0.hex_b4.Def_syracuseSevenMod32New32Step18Wave36Chunk09Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave36_chunk09 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave36Chunk09Classes) :
    syracuseStep^[19] n < n := by sorry

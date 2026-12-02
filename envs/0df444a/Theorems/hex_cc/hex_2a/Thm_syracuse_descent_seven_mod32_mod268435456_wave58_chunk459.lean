-- Prove2me | Theorems.hex_cc.hex_2a.Thm_syracuse_descent_seven_mod32_mod268435456_wave58_chunk459
-- name    : syracuse_descent_seven_mod32_mod268435456_wave58_chunk459
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T05:29:39.115164+00:00
-- url     : https://prove2.me/theorems/cc2a3dfb-2c71-5f5a-94b7-7d530e8ca45c
-- title:
--   Syracuse 15-step descent, wave 58 chunk 459 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 58 chunk 459 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_3e.hex_f4.Def_syracuseSevenMod32New32Step18Wave58Chunk459Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave58_chunk459 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave58Chunk459Classes) :
    syracuseStep^[19] n < n := by sorry

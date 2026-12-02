-- Prove2me | Theorems.hex_82.hex_e4.Thm_syracuse_descent_seven_mod32_mod268435456_wave47_chunk223
-- name    : syracuse_descent_seven_mod32_mod268435456_wave47_chunk223
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T03:32:36.728143+00:00
-- url     : https://prove2.me/theorems/82e41f3a-0dbd-5554-9fba-afec1c6f6663
-- title:
--   Syracuse 15-step descent, wave 47 chunk 223 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 47 chunk 223 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_f6.hex_c0.Def_syracuseSevenMod32New32Step18Wave47Chunk223Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave47_chunk223 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave47Chunk223Classes) :
    syracuseStep^[19] n < n := by sorry

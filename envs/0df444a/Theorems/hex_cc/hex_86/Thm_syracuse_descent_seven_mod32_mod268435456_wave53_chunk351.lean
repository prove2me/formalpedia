-- Prove2me | Theorems.hex_cc.hex_86.Thm_syracuse_descent_seven_mod32_mod268435456_wave53_chunk351
-- name    : syracuse_descent_seven_mod32_mod268435456_wave53_chunk351
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:37:18.19657+00:00
-- url     : https://prove2.me/theorems/cc866301-352c-5735-8eaf-25b37ea65366
-- title:
--   Syracuse 15-step descent, wave 53 chunk 351 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 53 chunk 351 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_52.hex_fe.Def_syracuseSevenMod32New32Step18Wave53Chunk351Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave53_chunk351 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave53Chunk351Classes) :
    syracuseStep^[19] n < n := by sorry

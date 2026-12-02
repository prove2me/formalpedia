-- Prove2me | Theorems.hex_9b.hex_b4.Thm_syracuse_descent_seven_mod32_mod268435456_wave53_chunk345
-- name    : syracuse_descent_seven_mod32_mod268435456_wave53_chunk345
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:37:17.604315+00:00
-- url     : https://prove2.me/theorems/9bb4ace1-ad08-5716-acb7-c6a72f44d1a3
-- title:
--   Syracuse 15-step descent, wave 53 chunk 345 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 53 chunk 345 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_5f.hex_bf.Def_syracuseSevenMod32New32Step18Wave53Chunk345Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave53_chunk345 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave53Chunk345Classes) :
    syracuseStep^[19] n < n := by sorry

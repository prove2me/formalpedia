-- Prove2me | Theorems.hex_78.hex_45.Thm_syracuse_descent_seven_mod32_mod268435456_wave53_chunk354
-- name    : syracuse_descent_seven_mod32_mod268435456_wave53_chunk354
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:37:18.48292+00:00
-- url     : https://prove2.me/theorems/78454adc-61f9-5c67-999a-9397417cba02
-- title:
--   Syracuse 15-step descent, wave 53 chunk 354 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 53 chunk 354 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_87.hex_7e.Def_syracuseSevenMod32New32Step18Wave53Chunk354Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave53_chunk354 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave53Chunk354Classes) :
    syracuseStep^[19] n < n := by sorry

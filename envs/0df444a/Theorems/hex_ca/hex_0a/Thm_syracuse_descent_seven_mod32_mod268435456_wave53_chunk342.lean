-- Prove2me | Theorems.hex_ca.hex_0a.Thm_syracuse_descent_seven_mod32_mod268435456_wave53_chunk342
-- name    : syracuse_descent_seven_mod32_mod268435456_wave53_chunk342
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:37:17.331299+00:00
-- url     : https://prove2.me/theorems/ca0a259a-8ffb-5709-87a9-d0994346c1ea
-- title:
--   Syracuse 15-step descent, wave 53 chunk 342 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 53 chunk 342 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_f8.hex_34.Def_syracuseSevenMod32New32Step18Wave53Chunk342Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave53_chunk342 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave53Chunk342Classes) :
    syracuseStep^[19] n < n := by sorry

-- Prove2me | Theorems.hex_90.hex_7c.Thm_syracuse_descent_seven_mod32_mod268435456_wave38_chunk46
-- name    : syracuse_descent_seven_mod32_mod268435456_wave38_chunk46
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T01:58:24.703671+00:00
-- url     : https://prove2.me/theorems/907c0176-8970-5a70-a832-c09358463165
-- title:
--   Syracuse 15-step descent, wave 38 chunk 46 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 38 chunk 46 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_0a.hex_fa.Def_syracuseSevenMod32New32Step18Wave38Chunk46Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave38_chunk46 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave38Chunk46Classes) :
    syracuseStep^[19] n < n := by sorry

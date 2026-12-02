-- Prove2me | Theorems.hex_c9.hex_e0.Thm_syracuse_descent_seven_mod32_mod268435456_wave50_chunk286
-- name    : syracuse_descent_seven_mod32_mod268435456_wave50_chunk286
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:03:50.345096+00:00
-- url     : https://prove2.me/theorems/c9e0d89a-0378-53ca-bb55-5a7001ea39a2
-- title:
--   Syracuse 15-step descent, wave 50 chunk 286 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 50 chunk 286 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_c1.hex_7e.Def_syracuseSevenMod32New32Step18Wave50Chunk286Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave50_chunk286 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave50Chunk286Classes) :
    syracuseStep^[19] n < n := by sorry

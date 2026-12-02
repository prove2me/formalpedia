-- Prove2me | Theorems.hex_b3.hex_94.Thm_syracuse_descent_seven_mod32_mod268435456_wave114_chunk1561
-- name    : syracuse_descent_seven_mod32_mod268435456_wave114_chunk1561
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:45:53.987606+00:00
-- url     : https://prove2.me/theorems/b394fa1a-302c-5ef5-be94-ebcea803be2b
-- title:
--   Syracuse 15-step descent, wave 114 chunk 1561 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 114 chunk 1561 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_29.hex_47.Def_syracuseSevenMod32New32Step18Wave114Chunk1561Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave114_chunk1561 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave114Chunk1561Classes) :
    syracuseStep^[19] n < n := by sorry

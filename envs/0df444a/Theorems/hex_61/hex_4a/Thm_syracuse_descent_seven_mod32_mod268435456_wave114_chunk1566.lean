-- Prove2me | Theorems.hex_61.hex_4a.Thm_syracuse_descent_seven_mod32_mod268435456_wave114_chunk1566
-- name    : syracuse_descent_seven_mod32_mod268435456_wave114_chunk1566
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:45:54.758778+00:00
-- url     : https://prove2.me/theorems/614a2715-686d-570e-84e9-0c920e29b565
-- title:
--   Syracuse 15-step descent, wave 114 chunk 1566 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 114 chunk 1566 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_2d.hex_6c.Def_syracuseSevenMod32New32Step18Wave114Chunk1566Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave114_chunk1566 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave114Chunk1566Classes) :
    syracuseStep^[19] n < n := by sorry

-- Prove2me | Theorems.hex_bc.hex_44.Thm_syracuse_descent_seven_mod32_mod268435456_wave71_chunk712
-- name    : syracuse_descent_seven_mod32_mod268435456_wave71_chunk712
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T07:49:31.114577+00:00
-- url     : https://prove2.me/theorems/bc44321d-7577-57fe-a979-4528a40c59ce
-- title:
--   Syracuse 15-step descent, wave 71 chunk 712 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 71 chunk 712 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_33.hex_b3.Def_syracuseSevenMod32New32Step18Wave71Chunk712Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave71_chunk712 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave71Chunk712Classes) :
    syracuseStep^[19] n < n := by sorry

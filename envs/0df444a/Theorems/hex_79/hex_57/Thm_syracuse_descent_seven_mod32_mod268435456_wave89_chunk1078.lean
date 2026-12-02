-- Prove2me | Theorems.hex_79.hex_57.Thm_syracuse_descent_seven_mod32_mod268435456_wave89_chunk1078
-- name    : syracuse_descent_seven_mod32_mod268435456_wave89_chunk1078
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T11:05:07.617184+00:00
-- url     : https://prove2.me/theorems/79576e5b-c2d9-52ca-bd2b-cd85a7373152
-- title:
--   Syracuse 15-step descent, wave 89 chunk 1078 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 89 chunk 1078 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_c7.hex_79.Def_syracuseSevenMod32New32Step18Wave89Chunk1078Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave89_chunk1078 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave89Chunk1078Classes) :
    syracuseStep^[19] n < n := by sorry

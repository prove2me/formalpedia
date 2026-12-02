-- Prove2me | Theorems.hex_b3.hex_2b.Thm_syracuse_descent_seven_mod32_mod268435456_wave38_chunk55
-- name    : syracuse_descent_seven_mod32_mod268435456_wave38_chunk55
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T01:58:25.882208+00:00
-- url     : https://prove2.me/theorems/b32ba94d-4550-5dd0-8ec9-891b0b9e58b7
-- title:
--   Syracuse 15-step descent, wave 38 chunk 55 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 38 chunk 55 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_2d.hex_f6.Def_syracuseSevenMod32New32Step18Wave38Chunk55Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave38_chunk55 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave38Chunk55Classes) :
    syracuseStep^[19] n < n := by sorry

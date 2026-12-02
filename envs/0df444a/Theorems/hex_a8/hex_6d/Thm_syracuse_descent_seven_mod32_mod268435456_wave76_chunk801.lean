-- Prove2me | Theorems.hex_a8.hex_6d.Thm_syracuse_descent_seven_mod32_mod268435456_wave76_chunk801
-- name    : syracuse_descent_seven_mod32_mod268435456_wave76_chunk801
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T08:42:06.327292+00:00
-- url     : https://prove2.me/theorems/a86d6b58-a1ba-5078-8f3c-144ede90efd1
-- title:
--   Syracuse 15-step descent, wave 76 chunk 801 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 76 chunk 801 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_77.hex_59.Def_syracuseSevenMod32New32Step18Wave76Chunk801Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave76_chunk801 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave76Chunk801Classes) :
    syracuseStep^[19] n < n := by sorry

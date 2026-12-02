-- Prove2me | Theorems.hex_b5.hex_93.Thm_syracuse_descent_seven_mod32_mod268435456_wave60_chunk498
-- name    : syracuse_descent_seven_mod32_mod268435456_wave60_chunk498
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T05:51:23.08431+00:00
-- url     : https://prove2.me/theorems/b593a13b-b2a3-523b-9ff2-dfc8fa029695
-- title:
--   Syracuse 15-step descent, wave 60 chunk 498 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 60 chunk 498 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_3b.hex_a9.Def_syracuseSevenMod32New32Step18Wave60Chunk498Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave60_chunk498 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave60Chunk498Classes) :
    syracuseStep^[19] n < n := by sorry

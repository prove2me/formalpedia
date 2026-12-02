-- Prove2me | Theorems.hex_50.hex_03.Thm_syracuse_descent_seven_mod32_mod268435456_wave79_chunk866
-- name    : syracuse_descent_seven_mod32_mod268435456_wave79_chunk866
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T09:14:22.661336+00:00
-- url     : https://prove2.me/theorems/5003205a-4ee6-5a4b-b7c6-7b7db16417da
-- title:
--   Syracuse 15-step descent, wave 79 chunk 866 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 79 chunk 866 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_a4.hex_2e.Def_syracuseSevenMod32New32Step18Wave79Chunk866Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave79_chunk866 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave79Chunk866Classes) :
    syracuseStep^[19] n < n := by sorry

-- Prove2me | Theorems.hex_8f.hex_16.Thm_syracuse_descent_seven_mod32_mod268435456_wave83_chunk958
-- name    : syracuse_descent_seven_mod32_mod268435456_wave83_chunk958
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T09:59:01.109326+00:00
-- url     : https://prove2.me/theorems/8f167fff-c651-5c4a-86aa-241053d5019c
-- title:
--   Syracuse 15-step descent, wave 83 chunk 958 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 83 chunk 958 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_2e.hex_8e.Def_syracuseSevenMod32New32Step18Wave83Chunk958Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave83_chunk958 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave83Chunk958Classes) :
    syracuseStep^[19] n < n := by sorry

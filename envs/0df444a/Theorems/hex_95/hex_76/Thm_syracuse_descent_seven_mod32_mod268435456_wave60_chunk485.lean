-- Prove2me | Theorems.hex_95.hex_76.Thm_syracuse_descent_seven_mod32_mod268435456_wave60_chunk485
-- name    : syracuse_descent_seven_mod32_mod268435456_wave60_chunk485
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T05:51:21.511466+00:00
-- url     : https://prove2.me/theorems/9576c475-b3e9-5a23-952c-cd3f28232b91
-- title:
--   Syracuse 15-step descent, wave 60 chunk 485 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 60 chunk 485 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_6a.hex_b5.Def_syracuseSevenMod32New32Step18Wave60Chunk485Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave60_chunk485 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave60Chunk485Classes) :
    syracuseStep^[19] n < n := by sorry

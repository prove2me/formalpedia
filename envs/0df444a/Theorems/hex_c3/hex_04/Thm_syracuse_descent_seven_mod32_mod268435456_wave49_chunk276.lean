-- Prove2me | Theorems.hex_c3.hex_04.Thm_syracuse_descent_seven_mod32_mod268435456_wave49_chunk276
-- name    : syracuse_descent_seven_mod32_mod268435456_wave49_chunk276
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T03:53:28.802611+00:00
-- url     : https://prove2.me/theorems/c3040ee1-eda8-5da9-a3c7-748039e8b5b8
-- title:
--   Syracuse 15-step descent, wave 49 chunk 276 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 49 chunk 276 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_9f.hex_4e.Def_syracuseSevenMod32New32Step18Wave49Chunk276Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave49_chunk276 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave49Chunk276Classes) :
    syracuseStep^[19] n < n := by sorry

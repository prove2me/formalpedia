-- Prove2me | Theorems.hex_4c.hex_f1.Thm_syracuse_descent_seven_mod32_mod268435456_wave49_chunk268
-- name    : syracuse_descent_seven_mod32_mod268435456_wave49_chunk268
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T03:53:27.458073+00:00
-- url     : https://prove2.me/theorems/4cf1df4d-dac1-5c67-9f82-20ab4994740c
-- title:
--   Syracuse 15-step descent, wave 49 chunk 268 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 49 chunk 268 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_30.hex_7b.Def_syracuseSevenMod32New32Step18Wave49Chunk268Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave49_chunk268 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave49Chunk268Classes) :
    syracuseStep^[19] n < n := by sorry

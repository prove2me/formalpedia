-- Prove2me | Theorems.hex_6a.hex_e8.Thm_syracuse_descent_seven_mod32_mod268435456_wave94_chunk1161
-- name    : syracuse_descent_seven_mod32_mod268435456_wave94_chunk1161
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T11:59:35.364081+00:00
-- url     : https://prove2.me/theorems/6ae87d44-08a2-5043-8084-64915c47cba6
-- title:
--   Syracuse 15-step descent, wave 94 chunk 1161 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 94 chunk 1161 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_14.hex_9e.Def_syracuseSevenMod32New32Step18Wave94Chunk1161Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave94_chunk1161 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave94Chunk1161Classes) :
    syracuseStep^[19] n < n := by sorry

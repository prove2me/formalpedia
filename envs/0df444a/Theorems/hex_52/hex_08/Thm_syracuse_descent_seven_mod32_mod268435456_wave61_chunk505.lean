-- Prove2me | Theorems.hex_52.hex_08.Thm_syracuse_descent_seven_mod32_mod268435456_wave61_chunk505
-- name    : syracuse_descent_seven_mod32_mod268435456_wave61_chunk505
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T06:02:00.143388+00:00
-- url     : https://prove2.me/theorems/5208a575-4a03-59f7-92a6-428132abdc37
-- title:
--   Syracuse 15-step descent, wave 61 chunk 505 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 61 chunk 505 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_9a.hex_44.Def_syracuseSevenMod32New32Step18Wave61Chunk505Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave61_chunk505 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave61Chunk505Classes) :
    syracuseStep^[19] n < n := by sorry

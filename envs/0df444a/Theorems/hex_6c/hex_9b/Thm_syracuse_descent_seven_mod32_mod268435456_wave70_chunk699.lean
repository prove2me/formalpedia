-- Prove2me | Theorems.hex_6c.hex_9b.Thm_syracuse_descent_seven_mod32_mod268435456_wave70_chunk699
-- name    : syracuse_descent_seven_mod32_mod268435456_wave70_chunk699
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T07:37:59.704162+00:00
-- url     : https://prove2.me/theorems/6c9b435f-ae4e-59f8-87d4-0123b70e3ea0
-- title:
--   Syracuse 15-step descent, wave 70 chunk 699 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 70 chunk 699 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_48.hex_11.Def_syracuseSevenMod32New32Step18Wave70Chunk699Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave70_chunk699 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave70Chunk699Classes) :
    syracuseStep^[19] n < n := by sorry

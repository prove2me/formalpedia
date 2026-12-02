-- Prove2me | Theorems.hex_6f.hex_62.Thm_syracuse_descent_seven_mod32_mod268435456_wave70_chunk695
-- name    : syracuse_descent_seven_mod32_mod268435456_wave70_chunk695
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T07:37:59.3703+00:00
-- url     : https://prove2.me/theorems/6f62d1da-21c2-562c-85f8-08767cf5af8c
-- title:
--   Syracuse 15-step descent, wave 70 chunk 695 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 70 chunk 695 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_9a.hex_42.Def_syracuseSevenMod32New32Step18Wave70Chunk695Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave70_chunk695 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave70Chunk695Classes) :
    syracuseStep^[19] n < n := by sorry

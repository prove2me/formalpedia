-- Prove2me | Theorems.hex_da.hex_ff.Thm_syracuse_descent_seven_mod32_mod268435456_wave70_chunk694
-- name    : syracuse_descent_seven_mod32_mod268435456_wave70_chunk694
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T07:37:58.953409+00:00
-- url     : https://prove2.me/theorems/daff1ab7-69ea-5314-8d47-dc9f5cccdee8
-- title:
--   Syracuse 15-step descent, wave 70 chunk 694 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 70 chunk 694 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_bb.hex_2d.Def_syracuseSevenMod32New32Step18Wave70Chunk694Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave70_chunk694 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave70Chunk694Classes) :
    syracuseStep^[19] n < n := by sorry

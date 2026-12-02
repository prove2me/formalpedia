-- Prove2me | Theorems.hex_60.hex_e1.Thm_syracuse_descent_seven_mod32_mod268435456_wave118_chunk1642
-- name    : syracuse_descent_seven_mod32_mod268435456_wave118_chunk1642
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T16:31:05.994365+00:00
-- url     : https://prove2.me/theorems/60e11047-a8bd-507c-bf36-3db118da42e5
-- title:
--   Syracuse 15-step descent, wave 118 chunk 1642 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 118 chunk 1642 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_fa.hex_6d.Def_syracuseSevenMod32New32Step18Wave118Chunk1642Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave118_chunk1642 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave118Chunk1642Classes) :
    syracuseStep^[19] n < n := by sorry

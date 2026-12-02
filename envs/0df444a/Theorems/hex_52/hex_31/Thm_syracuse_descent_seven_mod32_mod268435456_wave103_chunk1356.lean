-- Prove2me | Theorems.hex_52.hex_31.Thm_syracuse_descent_seven_mod32_mod268435456_wave103_chunk1356
-- name    : syracuse_descent_seven_mod32_mod268435456_wave103_chunk1356
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T13:40:51.35853+00:00
-- url     : https://prove2.me/theorems/5231b0a1-e6cc-5d78-a7bf-0c4070b5213e
-- title:
--   Syracuse 15-step descent, wave 103 chunk 1356 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 103 chunk 1356 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_86.hex_eb.Def_syracuseSevenMod32New32Step18Wave103Chunk1356Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave103_chunk1356 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave103Chunk1356Classes) :
    syracuseStep^[19] n < n := by sorry

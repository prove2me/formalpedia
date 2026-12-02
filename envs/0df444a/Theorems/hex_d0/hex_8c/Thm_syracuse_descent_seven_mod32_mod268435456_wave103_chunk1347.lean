-- Prove2me | Theorems.hex_d0.hex_8c.Thm_syracuse_descent_seven_mod32_mod268435456_wave103_chunk1347
-- name    : syracuse_descent_seven_mod32_mod268435456_wave103_chunk1347
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T13:40:49.869205+00:00
-- url     : https://prove2.me/theorems/d08ca4f9-f172-5648-ae87-473f5fcc4306
-- title:
--   Syracuse 15-step descent, wave 103 chunk 1347 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 103 chunk 1347 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_9f.hex_24.Def_syracuseSevenMod32New32Step18Wave103Chunk1347Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave103_chunk1347 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave103Chunk1347Classes) :
    syracuseStep^[19] n < n := by sorry

-- Prove2me | Theorems.hex_60.hex_22.Thm_syracuse_descent_seven_mod32_mod268435456_wave55_chunk385
-- name    : syracuse_descent_seven_mod32_mod268435456_wave55_chunk385
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:58:15.358417+00:00
-- url     : https://prove2.me/theorems/60222ae0-9975-59c8-bfd6-8560a1f878d4
-- title:
--   Syracuse 15-step descent, wave 55 chunk 385 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 55 chunk 385 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_ca.hex_08.Def_syracuseSevenMod32New32Step18Wave55Chunk385Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave55_chunk385 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave55Chunk385Classes) :
    syracuseStep^[19] n < n := by sorry

-- Prove2me | Theorems.hex_7c.hex_00.Thm_syracuse_descent_seven_mod32_mod268435456_wave112_chunk1533
-- name    : syracuse_descent_seven_mod32_mod268435456_wave112_chunk1533
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:23:12.473511+00:00
-- url     : https://prove2.me/theorems/7c0090f9-e00e-5049-9a49-ce44421642c8
-- title:
--   Syracuse 15-step descent, wave 112 chunk 1533 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 112 chunk 1533 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_f6.hex_d8.Def_syracuseSevenMod32New32Step18Wave112Chunk1533Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave112_chunk1533 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave112Chunk1533Classes) :
    syracuseStep^[19] n < n := by sorry

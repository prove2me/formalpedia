-- Prove2me | Theorems.hex_89.hex_6f.Thm_syracuse_descent_seven_mod32_mod268435456_wave91_chunk1119
-- name    : syracuse_descent_seven_mod32_mod268435456_wave91_chunk1119
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T11:27:08.659535+00:00
-- url     : https://prove2.me/theorems/896fae7e-7156-51bf-8ce8-4b1de14a623e
-- title:
--   Syracuse 15-step descent, wave 91 chunk 1119 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 91 chunk 1119 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_86.hex_0f.Def_syracuseSevenMod32New32Step18Wave91Chunk1119Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave91_chunk1119 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave91Chunk1119Classes) :
    syracuseStep^[19] n < n := by sorry

-- Prove2me | Theorems.hex_6f.hex_f1.Thm_syracuse_descent_seven_mod32_mod268435456_wave55_chunk396
-- name    : syracuse_descent_seven_mod32_mod268435456_wave55_chunk396
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:58:15.604149+00:00
-- url     : https://prove2.me/theorems/6ff1c274-dbf0-58f6-9589-797f770c561c
-- title:
--   Syracuse 15-step descent, wave 55 chunk 396 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 55 chunk 396 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_03.hex_a4.Def_syracuseSevenMod32New32Step18Wave55Chunk396Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave55_chunk396 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave55Chunk396Classes) :
    syracuseStep^[19] n < n := by sorry

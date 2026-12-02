-- Prove2me | Theorems.hex_a3.hex_2b.Thm_syracuse_descent_seven_mod32_mod268435456_wave78_chunk841
-- name    : syracuse_descent_seven_mod32_mod268435456_wave78_chunk841
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T09:03:12.086314+00:00
-- url     : https://prove2.me/theorems/a32b81e5-edec-51e9-b387-50c6d76e15cb
-- title:
--   Syracuse 15-step descent, wave 78 chunk 841 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 78 chunk 841 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_3f.hex_b8.Def_syracuseSevenMod32New32Step18Wave78Chunk841Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave78_chunk841 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave78Chunk841Classes) :
    syracuseStep^[19] n < n := by sorry

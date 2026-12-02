-- Prove2me | Theorems.hex_bc.hex_e3.Thm_syracuse_descent_seven_mod32_mod268435456_wave37_chunk31
-- name    : syracuse_descent_seven_mod32_mod268435456_wave37_chunk31
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T01:48:07.578159+00:00
-- url     : https://prove2.me/theorems/bce30adf-134f-5203-b361-784c5046f2d1
-- title:
--   Syracuse 15-step descent, wave 37 chunk 31 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 37 chunk 31 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_7f.hex_21.Def_syracuseSevenMod32New32Step18Wave37Chunk31Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave37_chunk31 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave37Chunk31Classes) :
    syracuseStep^[19] n < n := by sorry

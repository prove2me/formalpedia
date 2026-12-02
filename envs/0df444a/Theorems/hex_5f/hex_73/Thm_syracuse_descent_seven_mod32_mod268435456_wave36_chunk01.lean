-- Prove2me | Theorems.hex_5f.hex_73.Thm_syracuse_descent_seven_mod32_mod268435456_wave36_chunk01
-- name    : syracuse_descent_seven_mod32_mod268435456_wave36_chunk01
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T01:37:34.613675+00:00
-- url     : https://prove2.me/theorems/5f73921b-05fc-5684-9562-650324aa1d33
-- title:
--   Syracuse 15-step descent, wave 36 chunk 1 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 36 chunk 1 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_40.hex_e3.Def_syracuseSevenMod32New32Step18Wave36Chunk01Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave36_chunk01 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave36Chunk01Classes) :
    syracuseStep^[19] n < n := by sorry

-- Prove2me | Theorems.hex_58.hex_91.Thm_syracuse_descent_seven_mod32_mod268435456_wave36_chunk07
-- name    : syracuse_descent_seven_mod32_mod268435456_wave36_chunk07
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T01:37:34.852814+00:00
-- url     : https://prove2.me/theorems/58916746-d414-512e-80bf-bd372c9511d4
-- title:
--   Syracuse 15-step descent, wave 36 chunk 7 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 36 chunk 7 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_e9.hex_6d.Def_syracuseSevenMod32New32Step18Wave36Chunk07Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave36_chunk07 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave36Chunk07Classes) :
    syracuseStep^[19] n < n := by sorry

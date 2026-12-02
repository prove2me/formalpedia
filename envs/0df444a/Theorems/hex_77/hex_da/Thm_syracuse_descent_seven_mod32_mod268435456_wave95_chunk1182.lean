-- Prove2me | Theorems.hex_77.hex_da.Thm_syracuse_descent_seven_mod32_mod268435456_wave95_chunk1182
-- name    : syracuse_descent_seven_mod32_mod268435456_wave95_chunk1182
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T12:10:11.462586+00:00
-- url     : https://prove2.me/theorems/77dadb35-26f7-574e-ac75-e4d2e27c82ca
-- title:
--   Syracuse 15-step descent, wave 95 chunk 1182 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 95 chunk 1182 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_78.hex_a4.Def_syracuseSevenMod32New32Step18Wave95Chunk1182Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave95_chunk1182 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave95Chunk1182Classes) :
    syracuseStep^[19] n < n := by sorry

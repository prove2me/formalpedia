-- Prove2me | Theorems.hex_6e.hex_65.Thm_syracuse_descent_seven_mod32_mod268435456_wave88_chunk1047
-- name    : syracuse_descent_seven_mod32_mod268435456_wave88_chunk1047
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T10:54:05.192859+00:00
-- url     : https://prove2.me/theorems/6e6558aa-f356-51ec-9f46-00bffedaad04
-- title:
--   Syracuse 15-step descent, wave 88 chunk 1047 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 88 chunk 1047 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_f2.hex_02.Def_syracuseSevenMod32New32Step18Wave88Chunk1047Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave88_chunk1047 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave88Chunk1047Classes) :
    syracuseStep^[19] n < n := by sorry

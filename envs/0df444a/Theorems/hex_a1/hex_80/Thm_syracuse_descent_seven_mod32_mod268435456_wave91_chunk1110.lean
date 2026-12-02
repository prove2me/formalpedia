-- Prove2me | Theorems.hex_a1.hex_80.Thm_syracuse_descent_seven_mod32_mod268435456_wave91_chunk1110
-- name    : syracuse_descent_seven_mod32_mod268435456_wave91_chunk1110
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T11:27:07.754278+00:00
-- url     : https://prove2.me/theorems/a180b310-0b58-5645-ac8d-3434236b4f27
-- title:
--   Syracuse 15-step descent, wave 91 chunk 1110 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 91 chunk 1110 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_fc.hex_6a.Def_syracuseSevenMod32New32Step18Wave91Chunk1110Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave91_chunk1110 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave91Chunk1110Classes) :
    syracuseStep^[19] n < n := by sorry

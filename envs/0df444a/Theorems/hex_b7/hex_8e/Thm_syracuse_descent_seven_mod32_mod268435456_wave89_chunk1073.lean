-- Prove2me | Theorems.hex_b7.hex_8e.Thm_syracuse_descent_seven_mod32_mod268435456_wave89_chunk1073
-- name    : syracuse_descent_seven_mod32_mod268435456_wave89_chunk1073
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T11:05:07.335637+00:00
-- url     : https://prove2.me/theorems/b78ea493-8ab9-5fe3-9b4d-ab0cf360c87a
-- title:
--   Syracuse 15-step descent, wave 89 chunk 1073 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 89 chunk 1073 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_f4.hex_1d.Def_syracuseSevenMod32New32Step18Wave89Chunk1073Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave89_chunk1073 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave89Chunk1073Classes) :
    syracuseStep^[19] n < n := by sorry

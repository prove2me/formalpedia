-- Prove2me | Theorems.hex_a3.hex_91.Thm_syracuse_descent_seven_mod32_mod268435456_wave99_chunk1275
-- name    : syracuse_descent_seven_mod32_mod268435456_wave99_chunk1275
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T12:55:35.878662+00:00
-- url     : https://prove2.me/theorems/a391e661-dff4-57a9-9977-887088d786c8
-- title:
--   Syracuse 15-step descent, wave 99 chunk 1275 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 99 chunk 1275 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_c9.hex_f4.Def_syracuseSevenMod32New32Step18Wave99Chunk1275Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave99_chunk1275 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave99Chunk1275Classes) :
    syracuseStep^[19] n < n := by sorry

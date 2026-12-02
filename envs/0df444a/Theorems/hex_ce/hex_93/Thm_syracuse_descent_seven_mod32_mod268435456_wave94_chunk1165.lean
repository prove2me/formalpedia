-- Prove2me | Theorems.hex_ce.hex_93.Thm_syracuse_descent_seven_mod32_mod268435456_wave94_chunk1165
-- name    : syracuse_descent_seven_mod32_mod268435456_wave94_chunk1165
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T11:59:35.896527+00:00
-- url     : https://prove2.me/theorems/ce93bbc0-5bab-5789-90d2-e3bcc59ba2d6
-- title:
--   Syracuse 15-step descent, wave 94 chunk 1165 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 94 chunk 1165 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_c2.hex_38.Def_syracuseSevenMod32New32Step18Wave94Chunk1165Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave94_chunk1165 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave94Chunk1165Classes) :
    syracuseStep^[19] n < n := by sorry

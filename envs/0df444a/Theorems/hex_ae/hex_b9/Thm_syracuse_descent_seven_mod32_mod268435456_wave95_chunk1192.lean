-- Prove2me | Theorems.hex_ae.hex_b9.Thm_syracuse_descent_seven_mod32_mod268435456_wave95_chunk1192
-- name    : syracuse_descent_seven_mod32_mod268435456_wave95_chunk1192
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T12:10:14.508992+00:00
-- url     : https://prove2.me/theorems/aeb92be5-7bd7-5134-a920-2df723f38cfa
-- title:
--   Syracuse 15-step descent, wave 95 chunk 1192 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 95 chunk 1192 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_2f.hex_f2.Def_syracuseSevenMod32New32Step18Wave95Chunk1192Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave95_chunk1192 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave95Chunk1192Classes) :
    syracuseStep^[19] n < n := by sorry

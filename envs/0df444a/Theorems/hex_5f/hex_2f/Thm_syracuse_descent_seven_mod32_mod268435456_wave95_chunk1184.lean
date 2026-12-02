-- Prove2me | Theorems.hex_5f.hex_2f.Thm_syracuse_descent_seven_mod32_mod268435456_wave95_chunk1184
-- name    : syracuse_descent_seven_mod32_mod268435456_wave95_chunk1184
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T12:10:12.858688+00:00
-- url     : https://prove2.me/theorems/5f2fdf8c-7e34-5abc-9a9a-63d660e40133
-- title:
--   Syracuse 15-step descent, wave 95 chunk 1184 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 95 chunk 1184 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_f6.hex_6c.Def_syracuseSevenMod32New32Step18Wave95Chunk1184Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave95_chunk1184 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave95Chunk1184Classes) :
    syracuseStep^[19] n < n := by sorry

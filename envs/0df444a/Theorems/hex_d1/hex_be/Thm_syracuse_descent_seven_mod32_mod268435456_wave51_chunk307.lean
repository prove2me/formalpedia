-- Prove2me | Theorems.hex_d1.hex_be.Thm_syracuse_descent_seven_mod32_mod268435456_wave51_chunk307
-- name    : syracuse_descent_seven_mod32_mod268435456_wave51_chunk307
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:16:04.760428+00:00
-- url     : https://prove2.me/theorems/d1be5550-3c11-59e9-8ad7-3cec26986c41
-- title:
--   Syracuse 15-step descent, wave 51 chunk 307 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 51 chunk 307 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_db.hex_6f.Def_syracuseSevenMod32New32Step18Wave51Chunk307Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave51_chunk307 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave51Chunk307Classes) :
    syracuseStep^[19] n < n := by sorry

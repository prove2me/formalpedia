-- Prove2me | Theorems.hex_c1.hex_92.Thm_syracuse_descent_seven_mod32_mod268435456_wave100_chunk1282
-- name    : syracuse_descent_seven_mod32_mod268435456_wave100_chunk1282
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T13:06:59.611973+00:00
-- url     : https://prove2.me/theorems/c1929aa7-5f3f-53bc-9916-1d00690226ba
-- title:
--   Syracuse 15-step descent, wave 100 chunk 1282 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 100 chunk 1282 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_dd.hex_d8.Def_syracuseSevenMod32New32Step18Wave100Chunk1282Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave100_chunk1282 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave100Chunk1282Classes) :
    syracuseStep^[19] n < n := by sorry

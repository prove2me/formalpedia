-- Prove2me | Theorems.hex_81.hex_e5.Thm_syracuse_descent_seven_mod32_mod268435456_wave100_chunk1298
-- name    : syracuse_descent_seven_mod32_mod268435456_wave100_chunk1298
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T13:07:01.782055+00:00
-- url     : https://prove2.me/theorems/81e57993-a0e6-5542-8f31-e2b51f217477
-- title:
--   Syracuse 15-step descent, wave 100 chunk 1298 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 100 chunk 1298 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_ce.hex_d4.Def_syracuseSevenMod32New32Step18Wave100Chunk1298Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave100_chunk1298 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave100Chunk1298Classes) :
    syracuseStep^[19] n < n := by sorry

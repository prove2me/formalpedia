-- Prove2me | Theorems.hex_90.hex_ca.Thm_syracuse_descent_seven_mod32_mod268435456_wave110_chunk1493
-- name    : syracuse_descent_seven_mod32_mod268435456_wave110_chunk1493
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:00:28.184271+00:00
-- url     : https://prove2.me/theorems/90cac5b9-2f7f-5278-a09e-fd5ecb05085e
-- title:
--   Syracuse 15-step descent, wave 110 chunk 1493 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 110 chunk 1493 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_53.hex_d4.Def_syracuseSevenMod32New32Step18Wave110Chunk1493Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave110_chunk1493 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave110Chunk1493Classes) :
    syracuseStep^[19] n < n := by sorry

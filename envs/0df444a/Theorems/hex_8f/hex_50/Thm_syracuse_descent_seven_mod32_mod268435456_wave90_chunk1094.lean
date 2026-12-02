-- Prove2me | Theorems.hex_8f.hex_50.Thm_syracuse_descent_seven_mod32_mod268435456_wave90_chunk1094
-- name    : syracuse_descent_seven_mod32_mod268435456_wave90_chunk1094
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T11:15:44.000906+00:00
-- url     : https://prove2.me/theorems/8f50fa23-fd18-5cd1-b230-869e16b7da96
-- title:
--   Syracuse 15-step descent, wave 90 chunk 1094 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 90 chunk 1094 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_24.hex_ae.Def_syracuseSevenMod32New32Step18Wave90Chunk1094Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave90_chunk1094 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave90Chunk1094Classes) :
    syracuseStep^[19] n < n := by sorry

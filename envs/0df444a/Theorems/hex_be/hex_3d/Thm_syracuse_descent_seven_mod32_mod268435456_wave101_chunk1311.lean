-- Prove2me | Theorems.hex_be.hex_3d.Thm_syracuse_descent_seven_mod32_mod268435456_wave101_chunk1311
-- name    : syracuse_descent_seven_mod32_mod268435456_wave101_chunk1311
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T13:18:16.485673+00:00
-- url     : https://prove2.me/theorems/be3da0df-e38d-5e1f-994a-e4cad125c6a1
-- title:
--   Syracuse 15-step descent, wave 101 chunk 1311 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 101 chunk 1311 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_2d.hex_fd.Def_syracuseSevenMod32New32Step18Wave101Chunk1311Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave101_chunk1311 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave101Chunk1311Classes) :
    syracuseStep^[19] n < n := by sorry

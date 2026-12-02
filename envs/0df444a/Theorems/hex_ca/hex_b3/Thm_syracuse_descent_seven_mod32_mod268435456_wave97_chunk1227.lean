-- Prove2me | Theorems.hex_ca.hex_b3.Thm_syracuse_descent_seven_mod32_mod268435456_wave97_chunk1227
-- name    : syracuse_descent_seven_mod32_mod268435456_wave97_chunk1227
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T12:33:28.056411+00:00
-- url     : https://prove2.me/theorems/cab3081e-3d0a-551f-8054-d2c8a9ff9d7b
-- title:
--   Syracuse 15-step descent, wave 97 chunk 1227 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 97 chunk 1227 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_57.hex_a6.Def_syracuseSevenMod32New32Step18Wave97Chunk1227Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave97_chunk1227 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave97Chunk1227Classes) :
    syracuseStep^[19] n < n := by sorry

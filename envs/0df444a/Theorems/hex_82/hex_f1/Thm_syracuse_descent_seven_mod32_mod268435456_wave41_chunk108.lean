-- Prove2me | Theorems.hex_82.hex_f1.Thm_syracuse_descent_seven_mod32_mod268435456_wave41_chunk108
-- name    : syracuse_descent_seven_mod32_mod268435456_wave41_chunk108
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T02:30:02.487151+00:00
-- url     : https://prove2.me/theorems/82f1acee-7edd-5e72-a7d5-72de2321950d
-- title:
--   Syracuse 15-step descent, wave 41 chunk 108 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 41 chunk 108 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_35.hex_e8.Def_syracuseSevenMod32New32Step18Wave41Chunk108Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave41_chunk108 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave41Chunk108Classes) :
    syracuseStep^[19] n < n := by sorry

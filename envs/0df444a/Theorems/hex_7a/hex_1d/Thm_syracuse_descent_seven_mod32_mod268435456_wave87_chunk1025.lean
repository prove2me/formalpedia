-- Prove2me | Theorems.hex_7a.hex_1d.Thm_syracuse_descent_seven_mod32_mod268435456_wave87_chunk1025
-- name    : syracuse_descent_seven_mod32_mod268435456_wave87_chunk1025
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T10:42:59.850763+00:00
-- url     : https://prove2.me/theorems/7a1d5eea-e8ba-5ccc-8da3-361a26036962
-- title:
--   Syracuse 15-step descent, wave 87 chunk 1025 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 87 chunk 1025 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_fe.hex_ac.Def_syracuseSevenMod32New32Step18Wave87Chunk1025Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave87_chunk1025 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave87Chunk1025Classes) :
    syracuseStep^[19] n < n := by sorry

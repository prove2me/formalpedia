-- Prove2me | Theorems.hex_cb.hex_74.Thm_syracuse_descent_seven_mod32_mod268435456_wave119_chunk1677
-- name    : syracuse_descent_seven_mod32_mod268435456_wave119_chunk1677
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T16:42:23.527336+00:00
-- url     : https://prove2.me/theorems/cb74c684-fdf9-5955-9eef-f1caf7c1d78b
-- title:
--   Syracuse 15-step descent, wave 119 chunk 1677 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 119 chunk 1677 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_ca.hex_9b.Def_syracuseSevenMod32New32Step18Wave119Chunk1677Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave119_chunk1677 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave119Chunk1677Classes) :
    syracuseStep^[19] n < n := by sorry

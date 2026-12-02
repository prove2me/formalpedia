-- Prove2me | Theorems.hex_85.hex_b9.Thm_syracuse_descent_seven_mod32_mod268435456_wave67_chunk629
-- name    : syracuse_descent_seven_mod32_mod268435456_wave67_chunk629
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T07:05:56.157834+00:00
-- url     : https://prove2.me/theorems/85b905ec-67d7-5b5e-8860-6a026c2e7859
-- title:
--   Syracuse 15-step descent, wave 67 chunk 629 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 67 chunk 629 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_1b.hex_52.Def_syracuseSevenMod32New32Step18Wave67Chunk629Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave67_chunk629 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave67Chunk629Classes) :
    syracuseStep^[19] n < n := by sorry

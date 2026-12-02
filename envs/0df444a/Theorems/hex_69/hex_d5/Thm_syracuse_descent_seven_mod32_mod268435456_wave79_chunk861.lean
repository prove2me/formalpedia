-- Prove2me | Theorems.hex_69.hex_d5.Thm_syracuse_descent_seven_mod32_mod268435456_wave79_chunk861
-- name    : syracuse_descent_seven_mod32_mod268435456_wave79_chunk861
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T09:14:22.321776+00:00
-- url     : https://prove2.me/theorems/69d5f23a-8772-52d6-91d0-c8d8d922e994
-- title:
--   Syracuse 15-step descent, wave 79 chunk 861 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 79 chunk 861 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_cc.hex_43.Def_syracuseSevenMod32New32Step18Wave79Chunk861Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave79_chunk861 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave79Chunk861Classes) :
    syracuseStep^[19] n < n := by sorry

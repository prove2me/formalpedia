-- Prove2me | Theorems.hex_90.hex_9d.Thm_syracuse_descent_seven_mod32_mod268435456_wave108_chunk1454
-- name    : syracuse_descent_seven_mod32_mod268435456_wave108_chunk1454
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T14:37:27.226417+00:00
-- url     : https://prove2.me/theorems/909dfcb4-422f-53a2-986f-abd56c08e0c9
-- title:
--   Syracuse 15-step descent, wave 108 chunk 1454 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 108 chunk 1454 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_ff.hex_de.Def_syracuseSevenMod32New32Step18Wave108Chunk1454Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave108_chunk1454 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave108Chunk1454Classes) :
    syracuseStep^[19] n < n := by sorry

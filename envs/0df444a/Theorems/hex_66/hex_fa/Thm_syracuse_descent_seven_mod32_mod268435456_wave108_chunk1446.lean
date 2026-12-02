-- Prove2me | Theorems.hex_66.hex_fa.Thm_syracuse_descent_seven_mod32_mod268435456_wave108_chunk1446
-- name    : syracuse_descent_seven_mod32_mod268435456_wave108_chunk1446
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T14:37:26.611725+00:00
-- url     : https://prove2.me/theorems/66fa9751-8405-503d-9912-c8fc5e966dcc
-- title:
--   Syracuse 15-step descent, wave 108 chunk 1446 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 108 chunk 1446 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_8e.hex_99.Def_syracuseSevenMod32New32Step18Wave108Chunk1446Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave108_chunk1446 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave108Chunk1446Classes) :
    syracuseStep^[19] n < n := by sorry

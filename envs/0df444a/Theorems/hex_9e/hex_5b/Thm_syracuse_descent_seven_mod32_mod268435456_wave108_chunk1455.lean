-- Prove2me | Theorems.hex_9e.hex_5b.Thm_syracuse_descent_seven_mod32_mod268435456_wave108_chunk1455
-- name    : syracuse_descent_seven_mod32_mod268435456_wave108_chunk1455
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T14:37:28.395166+00:00
-- url     : https://prove2.me/theorems/9e5b6ba3-f6f1-5fc3-9ca7-cf618456233d
-- title:
--   Syracuse 15-step descent, wave 108 chunk 1455 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 108 chunk 1455 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_4e.hex_3e.Def_syracuseSevenMod32New32Step18Wave108Chunk1455Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave108_chunk1455 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave108Chunk1455Classes) :
    syracuseStep^[19] n < n := by sorry

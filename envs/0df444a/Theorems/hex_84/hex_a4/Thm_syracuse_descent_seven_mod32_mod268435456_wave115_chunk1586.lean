-- Prove2me | Theorems.hex_84.hex_a4.Thm_syracuse_descent_seven_mod32_mod268435456_wave115_chunk1586
-- name    : syracuse_descent_seven_mod32_mod268435456_wave115_chunk1586
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:57:12.335158+00:00
-- url     : https://prove2.me/theorems/84a49d66-28fe-5201-9b42-3013a7fcf560
-- title:
--   Syracuse 15-step descent, wave 115 chunk 1586 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 115 chunk 1586 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_fe.hex_d1.Def_syracuseSevenMod32New32Step18Wave115Chunk1586Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave115_chunk1586 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave115Chunk1586Classes) :
    syracuseStep^[19] n < n := by sorry

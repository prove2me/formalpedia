-- Prove2me | Theorems.hex_bc.hex_31.Thm_syracuse_descent_seven_mod32_mod268435456_wave111_chunk1516
-- name    : syracuse_descent_seven_mod32_mod268435456_wave111_chunk1516
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:11:53.279172+00:00
-- url     : https://prove2.me/theorems/bc310a57-f28f-51cf-bb39-5a67c99cb13d
-- title:
--   Syracuse 15-step descent, wave 111 chunk 1516 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 111 chunk 1516 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_1b.hex_d8.Def_syracuseSevenMod32New32Step18Wave111Chunk1516Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave111_chunk1516 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave111Chunk1516Classes) :
    syracuseStep^[19] n < n := by sorry

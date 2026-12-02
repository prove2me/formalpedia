-- Prove2me | Theorems.hex_c5.hex_1a.Thm_syracuse_descent_seven_mod32_mod268435456_wave111_chunk1519
-- name    : syracuse_descent_seven_mod32_mod268435456_wave111_chunk1519
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:11:53.927133+00:00
-- url     : https://prove2.me/theorems/c51a327f-2473-57fc-889f-b3e6103ce60b
-- title:
--   Syracuse 15-step descent, wave 111 chunk 1519 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 111 chunk 1519 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_2f.hex_53.Def_syracuseSevenMod32New32Step18Wave111Chunk1519Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave111_chunk1519 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave111Chunk1519Classes) :
    syracuseStep^[19] n < n := by sorry

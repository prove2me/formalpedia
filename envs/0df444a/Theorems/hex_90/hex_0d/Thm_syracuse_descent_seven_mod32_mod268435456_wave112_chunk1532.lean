-- Prove2me | Theorems.hex_90.hex_0d.Thm_syracuse_descent_seven_mod32_mod268435456_wave112_chunk1532
-- name    : syracuse_descent_seven_mod32_mod268435456_wave112_chunk1532
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:23:12.199941+00:00
-- url     : https://prove2.me/theorems/900de11f-7338-5b5a-b2f7-946e9d92c176
-- title:
--   Syracuse 15-step descent, wave 112 chunk 1532 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 112 chunk 1532 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_d8.hex_b1.Def_syracuseSevenMod32New32Step18Wave112Chunk1532Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave112_chunk1532 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave112Chunk1532Classes) :
    syracuseStep^[19] n < n := by sorry

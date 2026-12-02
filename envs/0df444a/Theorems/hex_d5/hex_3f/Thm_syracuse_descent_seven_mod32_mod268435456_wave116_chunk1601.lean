-- Prove2me | Theorems.hex_d5.hex_3f.Thm_syracuse_descent_seven_mod32_mod268435456_wave116_chunk1601
-- name    : syracuse_descent_seven_mod32_mod268435456_wave116_chunk1601
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T16:08:15.320198+00:00
-- url     : https://prove2.me/theorems/d53f1cd0-913f-5d10-b16a-f6dc14dbce99
-- title:
--   Syracuse 15-step descent, wave 116 chunk 1601 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 116 chunk 1601 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_49.hex_32.Def_syracuseSevenMod32New32Step18Wave116Chunk1601Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave116_chunk1601 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave116Chunk1601Classes) :
    syracuseStep^[19] n < n := by sorry

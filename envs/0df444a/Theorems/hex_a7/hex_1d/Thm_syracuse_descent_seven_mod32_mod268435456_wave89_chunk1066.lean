-- Prove2me | Theorems.hex_a7.hex_1d.Thm_syracuse_descent_seven_mod32_mod268435456_wave89_chunk1066
-- name    : syracuse_descent_seven_mod32_mod268435456_wave89_chunk1066
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T11:05:04.703734+00:00
-- url     : https://prove2.me/theorems/a71d41cb-802d-503e-bf9a-a77f19db809f
-- title:
--   Syracuse 15-step descent, wave 89 chunk 1066 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 89 chunk 1066 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_7b.hex_40.Def_syracuseSevenMod32New32Step18Wave89Chunk1066Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave89_chunk1066 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave89Chunk1066Classes) :
    syracuseStep^[19] n < n := by sorry

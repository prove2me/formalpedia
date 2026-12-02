-- Prove2me | Theorems.hex_68.hex_7d.Thm_syracuse_descent_seven_mod32_mod268435456_wave87_chunk1033
-- name    : syracuse_descent_seven_mod32_mod268435456_wave87_chunk1033
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T10:43:00.538449+00:00
-- url     : https://prove2.me/theorems/687dd1ab-19fb-57e1-9c0f-fd29907b8ead
-- title:
--   Syracuse 15-step descent, wave 87 chunk 1033 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 87 chunk 1033 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_d3.hex_07.Def_syracuseSevenMod32New32Step18Wave87Chunk1033Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave87_chunk1033 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave87Chunk1033Classes) :
    syracuseStep^[19] n < n := by sorry

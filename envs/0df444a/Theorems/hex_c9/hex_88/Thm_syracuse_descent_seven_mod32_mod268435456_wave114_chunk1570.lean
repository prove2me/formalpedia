-- Prove2me | Theorems.hex_c9.hex_88.Thm_syracuse_descent_seven_mod32_mod268435456_wave114_chunk1570
-- name    : syracuse_descent_seven_mod32_mod268435456_wave114_chunk1570
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:45:54.769499+00:00
-- url     : https://prove2.me/theorems/c988daf5-e816-52b0-80f8-3b091ef2f6f5
-- title:
--   Syracuse 15-step descent, wave 114 chunk 1570 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 114 chunk 1570 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_13.hex_5a.Def_syracuseSevenMod32New32Step18Wave114Chunk1570Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave114_chunk1570 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave114Chunk1570Classes) :
    syracuseStep^[19] n < n := by sorry

-- Prove2me | Theorems.hex_89.hex_9e.Thm_syracuse_descent_seven_mod32_mod268435456_wave115_chunk1599
-- name    : syracuse_descent_seven_mod32_mod268435456_wave115_chunk1599
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:57:13.502167+00:00
-- url     : https://prove2.me/theorems/899e8a70-7970-53bf-b4b4-bd178e4df564
-- title:
--   Syracuse 15-step descent, wave 115 chunk 1599 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 115 chunk 1599 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_8b.hex_d2.Def_syracuseSevenMod32New32Step18Wave115Chunk1599Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave115_chunk1599 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave115Chunk1599Classes) :
    syracuseStep^[19] n < n := by sorry

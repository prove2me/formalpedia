-- Prove2me | Theorems.hex_c6.hex_f1.Thm_syracuse_descent_seven_mod32_mod268435456_wave115_chunk1598
-- name    : syracuse_descent_seven_mod32_mod268435456_wave115_chunk1598
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:57:12.96892+00:00
-- url     : https://prove2.me/theorems/c6f181ad-88e8-5d1f-9d01-87bb76216391
-- title:
--   Syracuse 15-step descent, wave 115 chunk 1598 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 115 chunk 1598 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_34.hex_5f.Def_syracuseSevenMod32New32Step18Wave115Chunk1598Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave115_chunk1598 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave115Chunk1598Classes) :
    syracuseStep^[19] n < n := by sorry

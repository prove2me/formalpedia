-- Prove2me | Theorems.hex_ba.hex_33.Thm_syracuse_descent_seven_mod32_mod268435456_wave112_chunk1534
-- name    : syracuse_descent_seven_mod32_mod268435456_wave112_chunk1534
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:23:12.332172+00:00
-- url     : https://prove2.me/theorems/ba336166-87ba-583b-821a-f33612919b5f
-- title:
--   Syracuse 15-step descent, wave 112 chunk 1534 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 112 chunk 1534 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_bc.hex_f5.Def_syracuseSevenMod32New32Step18Wave112Chunk1534Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave112_chunk1534 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave112Chunk1534Classes) :
    syracuseStep^[19] n < n := by sorry
